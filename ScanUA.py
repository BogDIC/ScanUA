# -*- coding: utf-8 -*-
# © BogDIC
"""ScanUA for ComicRack CE. Optional context command and modeless series cover preview."""
import clr
import re
import time
import datetime
clr.AddReference('System')
clr.AddReference('System.Windows.Forms')
clr.AddReference('System.Drawing')
from System import Environment, Guid, DateTime, String, Array, Char, Action, Object, Byte, AppDomain
from System.IO import Path, Directory, File, FileInfo, StreamReader, MemoryStream
from System.Threading import Thread
from System.Net import WebUtility, HttpWebRequest, DecompressionMethods
from System.Text import Encoding, UTF8Encoding, StringBuilder
from System.Text.RegularExpressions import Regex, RegexOptions
from System.Windows.Forms import DataGridViewColumnSortMode
from System.ComponentModel import BackgroundWorker
from System.Drawing import Size, Point, ContentAlignment, SystemColors, Color, Image, Bitmap
from System.Windows.Forms import (Form, Label, TextBox, Button, CheckBox, ComboBox, ComboBoxStyle,
    Control, MethodInvoker, FormWindowState, Screen, Cursor, Timer, ToolStrip, ToolStripButton,
    ToolStripMenuItem, LinkLabel, OpenFileDialog, DialogResult,
    PictureBox, PictureBoxSizeMode, CloseReason, FormBorderStyle,
    TableLayoutPanel, FlowLayoutPanel, Panel, Padding, DockStyle, AnchorStyles,
    AutoScaleMode, FormStartPosition, DataGridView, DataGridViewCheckBoxColumn, DataGridViewTextBoxColumn,
    DataGridViewAutoSizeColumnsMode, DataGridViewSelectionMode, SizeType, RowStyle,
    ColumnStyle, ScrollBars, FlowDirection, DataGridViewEditMode)

VERSION = '0.2.1'
USER_AGENT = 'ScanUA/' + VERSION + ' (ComicRack metadata importer)'
MAX_BYTES = 2 * 1024 * 1024
NUMBER_FIELDS = frozenset(['Year', 'Month', 'Day', 'Count'])
VOID = frozenset('area base br col embed hr img input link meta param source track wbr'.split())
IGNORE_TEXT = frozenset(['script', 'style', 'svg', 'button', 'form', 'noscript'])
def text(value):
    # IronPython 2.7.4 exposes a .NET String as str. unicode(value)
    # attempts an ASCII conversion even when the value is already Unicode.
    if value is None:
        return ''
    if isinstance(value, basestring):
        return value
    return '%s' % value


def clean(value):
    return re.sub(r'\s+', ' ', text(value)).strip()


class ScanError(Exception):
    pass


def _data_dir():
    return Path.Combine(Environment.GetFolderPath(
        Environment.SpecialFolder.LocalApplicationData), 'ScanUA')


def _log(stage, error=None):
    # Only fixed stage names, counts and exception types. No titles, paths,
    # addresses or raw exceptions in the support log.
    try:
        folder = _data_dir()
        Directory.CreateDirectory(folder)
        path = Path.Combine(folder, 'launch.log')
        line = DateTime.Now.ToString('yyyy-MM-dd HH:mm:ss.fff') + ' v' + VERSION
        line += ' T' + text(Thread.CurrentThread.ManagedThreadId) + ' ' + stage
        if error is not None:
            line += ' ' + type(error).__name__
        line += '\r\n'
        if File.Exists(path) and FileInfo(path).Length >= 65536:
            File.WriteAllText(path, line, UTF8Encoding(False))
        else:
            File.AppendAllText(path, line, UTF8Encoding(False))
    except Exception:
        # An unavailable log must never prevent a dialog from opening.
        pass


def _options():
    values = {'cover':True, 'direct':True}
    try:
        path = Path.Combine(_data_dir(), 'options.ini')
        if File.Exists(path):
            for line in File.ReadAllLines(path):
                key, unused, value = text(line).partition('=')
                if key in values and value in ('0', '1'):
                    values[key] = value == '1'
    except Exception as error:
        _log('options_read_error', error)
    return values


def _store_options(cover, direct):
    # Keep these outside the replaced plugin directory, separately from the
    # "overwrite" checkbox which must always reset for each new book.
    folder = _data_dir()
    Directory.CreateDirectory(folder)
    path = Path.Combine(folder, 'options.ini')
    tmp = path + '.' + Guid.NewGuid().ToString('N') + '.tmp'
    try:
        content = 'cover=%d\r\ndirect=%d\r\n' % (int(cover), int(direct))
        File.WriteAllText(tmp, content, UTF8Encoding(False))
        if File.Exists(path):
            File.Replace(tmp, path, None)
        else:
            File.Move(tmp, path)
    finally:
        if File.Exists(tmp):
            File.Delete(tmp)


SITES = ['ComixTopia', 'Зенко', 'FAUST']
ROOTS = ['https://comixtopia.in.ua','https://zenko.online','https://faust-web.com']
PREFIX = ['/titles/', '/titles/', '/manga/']
MAP_LIMIT = 6 * 1024 * 1024
_CURRENT = 0
_INDEX = {}
_TTL = 1800
_YEAR = re.compile(r'[\[(]\s*((?:19|20)\d\d)\s*[\])]')
_ERR = 'Вставте адресу картки серії на ComixTopia, Зенко або FAUST.'
_CHARS = dict(zip('абвгґдеєжзиіїйклмнопрстуфхцчшщьюя',
                  'a b v h g d e ie zh z y i yi i k l m n o p r s t u f kh ts ch sh shch . iu ia'.split()))
_CHARS['ь'] = ''
_CCHARS = dict(zip('абвгґдеєжзиіїйклмнопрстуфхцчшщьюя',
                   'a b v g g d e ye zh z i i yi j k l m n o p r s t u f h c ch sh sh . yu ya'.split()))
_CCHARS['ь']=''
def name_key(name, alt=False):
    chars = _CCHARS if alt else _CHARS
    tmp = ''.join(chars.get(x,x) for x in name.lower() if x not in "'’ʼ`‘")
    return re.sub(r'[^a-z0-9]+','-',tmp).strip('-')


def _relative(url):
    for i,root in enumerate(ROOTS):
        if url.startswith(root+'/'):
            return i,url[len(root):]
    raise ScanError(_ERR)


def _id_valid(site,slug):
    if site==1:
        return bool(re.match(r'^[1-9][0-9]{0,9}$',slug))
    return bool(re.match(r'^[A-Za-z0-9_-]{1,420}$',slug))


def card_url(site,slug):
    if site not in (0,1,2) or not _id_valid(site,slug):
        raise ScanError(_ERR)
    return ROOTS[site]+PREFIX[site]+slug


def normalize_book_url(value):
    value = re.sub(r'^(?:https?://)?(?:www\.)?', '', clean(value))
    value = 'https://' + re.split(r'[?#]',value,1)[0].rstrip('/')
    site,path = _relative(value)
    if not path.startswith(PREFIX[site]):
        raise ScanError(_ERR)
    return card_url(site,path[len(PREFIX[site]):])


def _check_download_url(url):
    site,path = _relative(url)
    if path=='/robots.txt' or (site!=1 and path=='/sitemap.xml'):
        return
    if site==1 and path in ('/catalog/comics','/catalog/maliopys'):
        return
    if site==0 and path=='/titles':
        return
    if not path.startswith(PREFIX[site]) or not _id_valid(site,path[len(PREFIX[site]):]):
        raise ScanError(_ERR)


def _is_link(v):
    return bool(re.match(r'(?i)^(?:[a-z]+://|(?:www\.)?(?:comixtopia\.in\.ua|zenko\.online|faust-web\.com)/)', v))


def _qclean(value):
    value=value.replace('_',' ')
    value=re.sub(r'(?i)\.(?:pdf|cb[rz7t]|zip|rar|7z|tar|epub)$','',value)
    value=re.sub(r'[\[(]([^\[\]()]{1,175})[\])]',lambda m:' '+m.group(1)+' ' if re.match(r'^[№#]?\d{1,3}$',m.group(1)) else ' ',value)
    value=re.sub(r'(?i)\s+(?:digital|укр|ua|ukr|hq|hd|скан|scan|\d{3,4}dpi)\s*$','',value)
    return clean(value.strip(' ._-–—'))


def _issue_number(n):
    n = clean(n).lstrip('№# ').replace(',','.')
    if re.match(r'^\d{1,5}(?:\.\d{1,3})?$',n):
        return (n.lstrip('0') or '0') if '.' not in n else str(int(n.split('.')[0]))+'.'+n.split('.')[1]
    return ''


def _split_name(v):
    base = _qclean(v)
    explicit=re.search(r'(?i)(?:\s*(?:№|#)\s*|\s+(?:випуск|вип\.?|issue|розділ|chapter|ch\.?)\s*)(\d{1,5}(?:[.,]\d{1,3})?)(?:\s+[-–—].*)?$',base)
    if explicit:
        return clean(base[:explicit.start()].strip(' .-–—')),_issue_number(explicit.group(1))
    bare=re.search(r'\s+(\d{1,4})$',base)
    if bare and not re.search(r'(?i)(?:том|vol\.?|книга|частина|part|volume|кн\.)\s+\d+$',base):
        if len(bare.group(1))<4 or bare.group(1).startswith('0'):
            return clean(base[:bare.start()].strip(' .-–—')),_issue_number(bare.group(1))
    return base,''


def book_query(book,full_names=False):
    path=_basename(_book_text(book,'FilePath')) or _basename(_book_text(book,'FileName'))
    series=_book_text(book,'Series')
    if '/' in series or '\\' in series:
        series=''
    title=_book_text(book,'Title')
    num=_issue_number(_book_text(book,'Number'))
    raw=unique([v for v in (series,title,path) if v])
    names=unique([v if full_names else _qclean(v) for v in raw if not _is_link(v)])
    if not num:
        for v in [path,title,series]:
            num=_split_name(v)[1]
            if num:break
    year=_book_text(book,'Year')
    if not re.match('^(19|20)\\d\\d$',year):
        m=_YEAR.search(' '.join(raw))
        year=m.group(1) if m else ''
    return names,num,year


def previous_link(book):
    sources=[]
    try:
        if hasattr(book,'GetCustomValue'):
            sources.append(book.GetCustomValue('ScanUA.URL'))
    except Exception:
        pass
    sources.append(_book_text(book,'Web'))
    for candidate in sources:
        try:
            if _is_link(clean(candidate)):
                return normalize_book_url(candidate)
        except ScanError:
            pass
    return ''




def json_codec():
    # The .NET Framework serializer is only needed when loading/saving data.
    clr.AddReference('System.Web.Extensions')
    from System.Web.Script.Serialization import JavaScriptSerializer
    return JavaScriptSerializer()


class Node(object):
    def __init__(self, tag, attrs=None, parent=None):
        self.tag, self.attrs, self.parent = tag, dict(attrs or []), parent
        self.children = []

    def all(self, tag=None):
        for child in self.children:
            if isinstance(child, Node):
                if tag is None or child.tag == tag:
                    yield child
                for found in child.all(tag):
                    yield found


# Only the public book card is parsed. Script/style code is never evaluated.
_TAGS = Regex(r"""<!--.*?-->|<(?<end>/?)(?<tag>[a-zA-Z][\w:-]*)(?<attrs>(?:[^>"']|"[^"]*"|'[^']*')*)>|(?<data>[^<]+)|<""", RegexOptions.Singleline)
_ATTRS = Regex(r"""(?<key>[\w:-]+)\s*=\s*(?:"(?<val>[^"]*)"|'(?<val>[^']*)'|(?<val>[^\s>]+))""")
_SKIP = Regex(r"""<(script|style|noscript|svg|iframe|template)\b[^>]*>.*?</\1\s*>|<!--.*?-->""",
              RegexOptions.Singleline | RegexOptions.IgnoreCase)


class Tree(object):
    def __init__(self, html):
        self.root = Node('document')
        stack = [self.root]
        for tag in _TAGS.Matches(_SKIP.Replace(html, '')):
            g = tag.Groups
            if g['data'].Success:
                stack[-1].children.append(WebUtility.HtmlDecode(g['data'].Value))
                continue
            name = g['tag'].Value.lower()
            if not name:
                continue
            if g['end'].Value:
                for i in range(len(stack) - 1, 0, -1):
                    if stack[i].tag == name:
                        del stack[i:]
                        break
                continue
            raw = g['attrs'].Value
            attrs = {}
            if name in ('a', 'img', 'meta', 'p'):
                for attr in _ATTRS.Matches(raw):
                    key = attr.Groups['key'].Value.lower()
                    if key in ('href', 'src', 'alt', 'class', 'name', 'content', 'property'):
                        attrs[key] = WebUtility.HtmlDecode(attr.Groups['val'].Value)
            node = Node(name, attrs, stack[-1])
            stack[-1].children.append(node)
            if name not in VOID and not raw.rstrip().endswith('/'):
                if len(stack) > 120:
                    raise ScanError('Сторінка надто складна для обробки.')
                stack.append(node)


def node_text(node, paragraphs=False):
    def parts(item):
        if not isinstance(item, Node):
            return [item]
        if item.tag in IGNORE_TEXT:
            return []
        result = []
        if item.tag == 'br':
            result.append('\n' if paragraphs else ' ')
        for child in item.children:
            result.extend(parts(child))
        if paragraphs and item.tag in ('p', 'li', 'blockquote'):
            result.append('\n\n')
        return result
    raw = ''.join(parts(node))
    if paragraphs:
        raw = re.sub(r'[^\S\n]+', ' ', raw)
        raw = re.sub(r' *\n *', '\n', raw)
        return re.sub(r'\n{3,}', '\n\n', raw).strip()
    return clean(raw)


def section_nodes(heading):
    """Read the value beside its heading, not subsequent unrelated sections."""
    parent = heading.parent
    index = parent.children.index(heading)
    return [n for n in parent.children[index + 1:]
            if isinstance(n, Node) and n.tag not in ('h1', 'h2', 'h3')]


def section_value(heading, paragraphs=False):
    nodes = section_nodes(heading)
    links = [a for n in nodes for a in ([n] if n.tag == 'a' else list(n.all('a')))]
    if links and not paragraphs:
        return ', '.join(unique([node_text(a) for a in links]))
    return ('\n\n' if paragraphs else ' ').join(
        x for x in [node_text(n, paragraphs) for n in nodes] if x).strip()


def unique(values):
    found, result = set(), []
    for value in values:
        if value and value not in found:
            result.append(value)
            found.add(value)
    return result


# Parse only public metadata in the document. Do not follow reader, account
# or image URLs, and never execute Javascript, HTML or linked content.
def _meta(doc, key):
    for m in doc.all('meta'):
        if m.attrs.get('property',m.attrs.get('name',''))==key:
            return clean(m.attrs.get('content'))
    return ''


def _attr(j,key,default=None):
    if j is not None and hasattr(j,'ContainsKey') and j.ContainsKey(key):
        val=j[key]
        if val is not None:return val
    return default


def _schema(html,kind):
    pattern = Regex(r"""<script\b[^>]*\btype\s*=\s*["']application/ld\+json["'][^>]*>(.*?)</script\s*>""",
                    RegexOptions.IgnoreCase | RegexOptions.Singleline)
    for m in pattern.Matches(html):
        try:
            j=json_codec().DeserializeObject(m.Groups[1].Value)
            if _attr(j,'@type')==kind:return j
        except Exception:
            continue
    return None


def _wordlist(values):
    if isinstance(values,basestring):return [clean(values)]
    return unique([clean(x) for x in values if isinstance(x,basestring)])


def _set_year(custom,value):
    m=re.match(r'^((?:19|20)\d\d)(?:$|-)',clean(value))
    if m:custom['ScanUA.Year']=m.group(1)


# Public cover assets only. Do not follow redirects or use arbitrary links
# in ComicRack records. Each card can load images from its own source only.
_COVER_ROOTS = ('https://comicbookstorage.fra1.cdn.digitaloceanspaces.com/img/comic/cover/',
                'https://storage.zenko.online/',
                'https://cdn.faust-web.com/covers/')
_COVER_LIMIT = 12 * 1024 * 1024


def _is_cover_url(url, site=None):
    if not isinstance(url, basestring) or not (1 <= len(url) < 2048):
        return False
    for i, root in enumerate(_COVER_ROOTS):
        if (site is not None and i != site) or not url.startswith(root):
            continue
        name, sep, query = url[len(root):].partition('?')
        # ComixTopia and FAUST may include spaces and Ukrainian letters
        # (usually percent-encoded). Zenko serves UUIDs with no extension.
        if (not name or name.startswith('.') or name.lower() in ('og-img.jpg', 'logo.png')
                or re.search(r'[\\/:?#\x00-\x1f\x7f]|%(?:00|2e|2f|5c)', name, re.I)):
            return False
        if i == 1 and not re.match(r'^[a-zA-Z0-9_~-]+(?:\.(?:jpe?g|png|webp))?$', name, re.I):
            return False
        if query and not re.match(r'^[a-zA-Z0-9_=&.%-]+$',query):
            return False
        return True
    return False


def _cover(custom, *candidates):
    site = _relative(custom['ScanUA.URL'])[0]
    for raw in candidates:
        if not isinstance(raw, basestring):
            continue
        url = raw.strip()
        if _is_cover_url(url, site):
            custom['ScanUA.CoverURL'] = url
            return


def _comix_picture(doc):
    # The Next.js preview sometimes wraps the CDN address. Use it only
    # when the page contains exactly one distinct comic cover.
    pictures = []
    for item in doc.all('img'):
        src = item.attrs.get('src','')
        if src.startswith('/_next/image?url='):
            src = WebUtility.UrlDecode(src.split('=',1)[1].split('&',1)[0])
        if _is_cover_url(src, 0) and src not in pictures:
            pictures.append(src)
    return pictures[0] if len(pictures) == 1 else ''


def _zenko_picture(j):
    data = _attr(j, 'image')
    if isinstance(data, basestring):
        return data
    if hasattr(data, 'ContainsKey'):
        return _attr(data, 'url') or _attr(data, 'contentUrl')
    if data is not None and hasattr(data, '__iter__'):
        for entry in data:
            if _is_cover_url(entry, 1):
                return entry
    return ''


def _put(target,key,val):
    val=clean(val)
    if val and val not in ('-', '—','null','Невідомо','Невідомий'):
        target[key]=val


def _comix(doc,head,fields,custom,issues,url):
    title=node_text(head)
    match=re.search(r'\s*\(((?:19|20)\d\d)\)\s*$',title)
    if match:
        _set_year(custom,match.group(1))
        title=title[:match.start()].strip()
    uk,sep,original=title.partition(' / ')
    _put(fields,'Series',uk)
    _put(custom,'ScanUA.OriginalTitle',original)
    _cover(custom, _meta(doc,'og:image'))
    if 'ScanUA.CoverURL' not in custom:
        _cover(custom, _comix_picture(doc))
    labels=0
    about=False
    for p in head.parent.all('p'):
        v=node_text(p)
        if about:
            fields['Summary']=node_text(p,True)
            break
        if v=='Опис':
            about=True
            continue
        k,sep,value=v.partition(':')
        if not sep:continue
        value=clean(value)
        if k=='Видавництво':
            _put(fields,'Publisher',value)
        elif k=='Автори':
            _put(custom,'ScanUA.Creators',value)
        elif k=='Жанри':
            _put(fields,'Genre',value)
        elif k.startswith('К-ть випусків'):
            custom['ScanUA.Progress']=value
            m=re.search(r'/\s*(\d{1,5})$',value)
            if m and int(m.group(1))>0:fields['Count']=int(m.group(1))
        else:continue
        labels+=1
    if not labels:
        raise ScanError('Не вдалося розпізнати дані серії ComixTopia.')
    base=url[len(ROOTS[0]):]+'/'
    for row in doc.all('tr'):
        a=next(row.all('a'),None)
        if a is None:continue
        path=a.attrs.get('href','')
        if not path.startswith(base) or not re.match(r'^\d+$',path[len(base):]):continue
        info=node_text(a)
        m=re.search(r'[#№]\s*(\d+(?:[.,]\d+)?)\s*(?:[-–—]\s*(.*))?$',info)
        if not m:continue
        num,credit=_issue_number(m.group(1)),clean(m.group(2))
        if not num:continue
        date=next((node_text(t) for t in row.all('td') if re.match(r'^\d\d\.\d\d\.\d{4}',node_text(t))), '')
        label='№'+num+('  ·  '+credit if credit else '')+('  ·  '+date[:10] if date else '')
        issues.append((num,label,credit,ROOTS[0]+path,date))


def _zenko(html,doc,fields,custom,url):
    j=_schema(html,'CreativeWorkSeries')
    if j is None:
        raise ScanError('Сайт Зенко не повернув даних твору. Картка може бути недоступна.')
    if _attr(j,'url') and normalize_book_url(_attr(j,'url'))!=url:
        raise ScanError('Адреса у відповіді Зенко не відповідає вибраному твору.')
    _put(fields,'Series',_attr(j,'name'))
    orig=[x for x in _wordlist(_attr(j,'alternateName',[])) if x!=fields.get('Series')]
    _put(custom,'ScanUA.OriginalTitle',' / '.join(orig))
    _set_year(custom,_attr(j,'datePublished'))
    _cover(custom, _zenko_picture(j), _meta(doc,'og:image'))
    _put(fields,'Summary',_attr(j,'description'))
    categories=_wordlist(_attr(j,'genre',[]))
    roles={'Статус перекладу':(custom,'ScanUA.TranslationStatus'),
           'Статус тайтлу':(custom,'ScanUA.Status'),
           'Кількість розділів':(custom,'ScanUA.Progress'),
           'Автор оригіналу':(fields,'Writer'), 'Художник':(fields,'Penciller'),
           'Тип':(fields,'Format')}
    for n in doc.all('div'):
        if len(n.children)!=1 or isinstance(n.children[0],Node):continue
        k=clean(n.children[0])
        if k not in roles:continue
        target,key=roles[k]
        if key in target:continue
        values=section_nodes(n)
        if not values:continue
        value=node_text(values[0])
        if key in ('Writer','Penciller'):
            people=unique([node_text(sub) for sub in values[0].children if isinstance(sub,Node)])
            if people:value=', '.join(people)
        if len(value)<350:_put(target,key,value)
    # Some series have public, structured metadata but no visible list of
    # roles or type on the guest page. Never infer roles from byline order.
    if 'Format' not in fields and categories and categories[0] in (
            'Комікс','Вебкомікс','Мальопис','Манґа','Манга','Манхва','Маньхва','Ранобе'):
        fields['Format']=categories[0]
    _put(fields,'Genre',', '.join(v for v in categories if v!=fields.get('Format')))
    teams=unique([clean(_attr(c,'name')) for c in _attr(j,'contributor',[]) if _attr(c,'@type')=='Organization'])
    _put(custom,'ScanUA.Team',', '.join(teams))
    if not fields.get('Writer') and not fields.get('Penciller'):
        _put(custom,'ScanUA.Creators',', '.join(unique([clean(_attr(c,'name')) for c in _attr(j,'author',[])])))


def _faust(doc,fields,custom,url):
    main=next(doc.all('main'),None)
    title=next(main.all('h1'),None) if main else None
    if title is None or 'Технічні роботи' in node_text(title) or _meta(doc,'og:type')!='article':
        raise ScanError('FAUST не повернув відкритої картки. Сайт може бути на технічному обслуговуванні.')
    canonical=_meta(doc,'og:url')
    if canonical and normalize_book_url(canonical)!=url:
        raise ScanError('FAUST повернув інше видання. Перевірте адресу.')
    _put(fields,'Series',node_text(title))
    _cover(custom, _meta(doc,'og:image'), next((img.attrs.get('src','') for img in main.all('img')
                   if 'seo-cover' in img.attrs.get('class','').split()), ''))
    desc=_meta(doc,'og:description')
    for p in main.all('p'):
        if 'seo-description' in p.attrs.get('class','').split():
            desc=node_text(p,True) or desc
        elif len(node_text(p))<380 and 'ScanUA.OriginalTitle' not in custom:
            _put(custom,'ScanUA.OriginalTitle',node_text(p))
    if desc:fields['Summary']=desc
    tag=_meta(doc,'og:title').lower().split(' — ')[-1].split(' · ')[0]
    for term,label in [('манґу','Манґа'),('манхву','Манхва'),('мальопис','Мальопис'),('маньхуа','Маньхуа'),('комікс','Комікс')]:
        if term in tag:
            fields['Format']=label
            break


def parse_book(html,url):
    url=normalize_book_url(url)
    site=_relative(url)[0]
    fields={'Web':url,'LanguageISO':'uk'}
    custom={'ScanUA.URL':url,'ScanUA.Source':SITES[site]}
    issues=[]
    doc=Tree(html).root
    if site==0:
        head=next(doc.all('h1'),None)
        if head is None:raise ScanError('Картка ComixTopia не відкрилася. Перевірте адресу або доступність сайту.')
        _comix(doc,head,fields,custom,issues,url)
    elif site==1:
        _zenko(html,doc,fields,custom,url)
    else:
        _faust(doc,fields,custom,url)
    if not fields.get('Series'):
        raise ScanError('Сайт не повернув назви твору. Дані не змінено.')
    if fields.get('Count')==1:
        fields['Title']=fields['Series']
    # Some Zenko series provide both a full preview and a smaller one.
    primary = custom.get('ScanUA.CoverURL', '')
    alt = _meta(doc, 'og:image') if site == 1 else ''
    if not (_is_cover_url(alt, site) and alt != primary and alt.split('?')[0] == primary.split('?')[0]):
        alt = ''
    return {'url':url,'title':fields['Series'],'fields':fields,'custom':custom,'issues':issues,
            'cover_alt':alt,
            'short_summary':site==1 and fields.get('Summary','').endswith(('...', '…'))}


def _edition_name(card):
    parts=[card['title']]
    for v in [card['custom'].get('ScanUA.Year'),card['fields'].get('Publisher'),card['custom'].get('ScanUA.OriginalTitle')]:
        if v:parts.append(v[:100])
    return '  ·  '.join(parts)


def with_issue(data,record):
    out=dict(data)
    out['fields'],out['custom']=dict(data['fields']),dict(data['custom'])
    if record:
        num,label,credit,url,date=record
        out['fields']['Number']=num
        out['custom']['ScanUA.IssueURL']=url
        _put(out['custom'],'ScanUA.IssueCredit',credit)
        _put(out['custom'],'ScanUA.Uploaded',date)
        if credit:
            m=re.search(r'\(([^()]+)\)$',credit)
            team=m.group(1) if m else credit
            if 'щорічник' not in team.lower():_put(out['custom'],'ScanUA.Team',team)
    return out




def allowed_by_robots(rules, url):
    _check_download_url(url)
    path = _relative(url)[1]
    groups, agents, entries = [], [], []
    for raw in rules.lstrip(u'\ufeff').splitlines():
        name, sep, val = raw.split('#', 1)[0].partition(':')
        name, val = name.strip().lower(), val.strip()
        if not sep:
            continue
        if name == 'user-agent':
            if entries:
                groups.append((agents, entries))
                agents, entries = [], []
            if val:
                agents.append(val.lower())
        elif agents and name in ('allow', 'disallow'):
            entries.append((name, val))
    if agents:
        groups.append((agents, entries))
    if not groups:
        raise ScanError('Не вдалося прочитати правила доступу до сайту. Спробуйте пізніше.')
    specific = [items for names, items in groups if 'scanua' in names]
    matches = specific or [items for names, items in groups if '*' in names]
    best, allowed = -1, True
    for items in matches:
        for name, rule in items:
            if not rule:
                continue
            anchored = rule.endswith('$')
            rule = rule[:-1] if anchored else rule
            parts = rule.split('*')
            if len(parts) > 16 or len(rule) > 1024:
                raise ScanError('Не вдалося перевірити правила сайту.')
            # Match '*' as a wildcard without interpreting arbitrary regular expressions.
            if not path.startswith(parts[0]):
                continue
            pos = len(parts[0])
            ok = True
            if len(parts) == 1:
                ok = not anchored or path == parts[0]
            else:
                for index, part in enumerate(parts[1:]):
                    if anchored and index == len(parts) - 2:
                        ok = path.endswith(part) and len(path) - len(part) >= pos
                        break
                    nextpos = path.find(part, pos)
                    if nextpos < 0:
                        ok = False
                        break
                    pos = nextpos + len(part)
            size = len(rule.replace('*', ''))
            if ok and (size > best or (size == best and name == 'allow')):
                best, allowed = size, name == 'allow'
    return allowed


class MissingCard(ScanError):
    pass


def _map_items(site,xml):
    try:
        clr.AddReference('System.Xml')
        from System.Xml import XmlReader, XmlReaderSettings, DtdProcessing, XmlDocument
        from System.IO import StringReader
        options=XmlReaderSettings()
        options.DtdProcessing=DtdProcessing.Prohibit
        options.XmlResolver=None
        options.MaxCharactersInDocument=MAP_LIMIT
        doc=XmlDocument()
        doc.XmlResolver=None
        s=StringReader(xml)
        reader=XmlReader.Create(s,options)
        try:doc.Load(reader)
        finally:
            reader.Dispose()
            s.Dispose()
        root=doc.DocumentElement
        if root.LocalName!='urlset':raise ValueError()
        prefix=ROOTS[site]+PREFIX[site]
        urls=[]
        for loc in root.GetElementsByTagName('loc',root.NamespaceURI):
            url=loc.InnerText.strip().rstrip('/')
            if loc.ParentNode.LocalName=='url' and url.startswith(prefix):
                slug=url[len(prefix):]
                if _id_valid(site,slug):urls.append(slug)
        if not urls:raise ValueError()
        return unique(urls)
    except Exception as error:
        _log('catalog_error',error)
        raise ScanError('Не вдалося прочитати карту сайту. Спробуйте пізніше або вставте адресу серії.')


def _local_titles_file(site):
    return Path.Combine(_data_dir(),{1:'zenko-titles.tsv',2:'faust-titles.tsv'}[site])


def _read_known_titles(site,entries):
    # Only allow source-specific IDs and normalized title keys in the local
    # file. The actual host and the path prefix always come from the plugin.
    try:
        path=_local_titles_file(site)
        if not File.Exists(path) or FileInfo(path).Length>1024*1024:return
        for line in File.ReadAllText(path,Encoding.UTF8).splitlines():
            row=line.split('\t')
            if not 3<=len(row)<=10 or not _id_valid(site,row[0]):continue
            if row[1] and not re.match(r'^(?:19|20)[0-9]{2}$',row[1]):continue
            if not all(re.match(r'^[a-z0-9][a-z0-9-]{0,249}$',a) for a in row[2:]):continue
            url=card_url(site,row[0])
            year,aliases=entries.get(url,('',()))
            entries[url]=(year or row[1],tuple(unique(list(aliases)+row[2:])[:24]))
    except Exception as error:
        _log('local_titles_read_error',error)


def _remember_title(card):
    # Only after Apply. Never store the search string, the file name or
    # data from another provider in the title index.
    url=card['url']
    site,pathpart=_relative(url)
    if site not in (1,2) or not pathpart.startswith(PREFIX[site]):return
    slug=pathpart[len(PREFIX[site]):]
    if not _id_valid(site,slug) or card_url(site,slug)!=url:return
    entries=_seed(site)
    year,known=entries.get(url,('',()))
    original=card['custom'].get('ScanUA.OriginalTitle','')
    names=[card['title']]+original.split(' / ')
    if site==2:names.append(slug)
    labels=unique([name_key(n) for n in names])
    labels=[n for n in labels if 0<len(n)<=250 and n not in known][:8]
    labels=labels[:24-len(known)]
    if not labels:return
    year=year or card['custom'].get('ScanUA.Year','')
    if not re.match(r'^(?:19|20)[0-9]{2}$',year):year=''
    path=_local_titles_file(site)
    line='\t'.join([slug,year]+labels)+'\r\n'
    if File.Exists(path) and FileInfo(path).Length+len(line)>1024*1024:return
    Directory.CreateDirectory(_data_dir())
    File.AppendAllText(path,line,UTF8Encoding(False))
    entries[url]=(year,tuple(list(known)+labels))
    _log('title_added site='+text(site))


def _seed(site):
    if site in _INDEX:return _INDEX[site]
    entries={}
    path=Path.Combine(ScriptPath,'series.tsv')
    if File.Exists(path):
        for line in File.ReadAllText(path,Encoding.UTF8).splitlines():
            row=line.split('\t')
            if len(row)<4 or row[0]!=str(site) or not _id_valid(site,row[1]):continue
            entries[card_url(site,row[1])] = (row[2],tuple(x for x in row[3:] if x))
        if site!=2 and not entries:raise ScanError('Не вдалося прочитати покажчик назв ScanUA.')
    elif site!=2:
        raise ScanError('Файл series.tsv відсутній. Установіть повний архів ScanUA.')
    if site in (1,2):_read_known_titles(site,entries)
    _INDEX[site]=entries
    return entries


def _public_zenko(html):
    j=_schema(html,'CollectionPage')
    main=_attr(j,'mainEntity')
    found={}
    for row in _attr(main,'itemListElement',[]):
        name=clean(_attr(row,'name'))
        url=clean(_attr(row,'url'))
        if name and re.match(r'^https://zenko\.online/titles/[1-9][0-9]{0,9}$',url):
            found[url]=('',(name_key(name),))
    if not found:
        for a in Tree(html).root.all('a'):
            p=a.attrs.get('href','')
            if not re.match(r'^/titles/[1-9][0-9]{0,9}$',p):continue
            image=next(a.all('img'),None)
            if image:
                name=clean(image.attrs.get('alt',''))
                if name.startswith('Обкладинка '):
                    found[ROOTS[1]+p]=('',(name_key(name[len('Обкладинка '):]),))
    if not found:raise ScanError('Сайт Зенко не повернув списку творів. Спробуйте пізніше.')
    return found


def _ranks(site,entries,names,year):
    scores={}
    for order,name in enumerate(names[:6]):
        plain=_qclean(name)
        base,num=_split_name(name)
        variants=unique([plain,base])
        exact_only=set()
        if site==2 and ('(' in name or '[' in name):
            # A parenthetical suffix may identify a different edition.
            # Prefer an exact catalog match before discarding annotations.
            full=re.sub(r'(?i)\.(?:pdf|cb[rz7t]|zip|rar|7z|tar|epub)$','',name)
            parts=[full[:m.end()] for m in re.finditer(r'[\[(][^\[\]()]{1,175}[\])]',full)]
            details=unique([full]+parts[-4:][::-1])
            basic=set(name_key(t) for t in variants)
            details=[t for t in details if name_key(t) not in basic]
            exact_only=set(details)
            variants=details+variants
        for vi,v in enumerate(variants):
            forms=[name_key(v)]
            if site==0:forms.append(name_key(v,True))
            for q in unique(forms):
                if not q:continue
                for url,entry in entries.items():
                    yr,labels=entry
                    best=None
                    for label in labels:
                        if label==q:rank=0
                        elif label.replace('-','')==q.replace('-',''):rank=1
                        elif v in exact_only or len(q)<3 or q.isdigit():continue
                        elif label.startswith(q+'-'):rank=2
                        elif '-'+q+'-' in '-'+label+'-':rank=3
                        else:continue
                        points=(rank, 0 if (year and yr==year) else 1, order,vi,len(label))
                        if best is None or points<best:best=points
                    if best is not None and (url not in scores or best<scores[url]):
                        scores[url]=best
    return sorted([(points,url) for url,points in scores.items()])


def _series_variants(names):
    # Apply less strict rules only if the regular search failed.
    result=[]
    for name in names[:6]:
        base=_split_name(name)[0]
        base=re.split(r'\s+[-–—]\s+',base,1)[0]
        base=re.sub(r'(?i)[\s.,:–—-]+(?:том|т\.|vol(?:ume)?\.?|книга|кн\.?|частина|part)\s*(?:[0-9]{1,4}|[ivx]{1,6})$', '',base)
        base=_split_name(base)[0]
        if len(name_key(base))<4 or name_key(base).isdigit():continue
        if name_key(base)!=name_key(name):result.append(base)
        if re.search(r'(?i)\s(?:і|й|та|and|&)\s',base):
            for word in ('і','та','й','&','and'):
                alt=re.sub(r'(?i)\s+(?:і|й|та|and|&)\s+',' '+word+' ',base)
                if name_key(alt)!=name_key(name):result.append(alt)
    return unique(result)


class ScanClient(object):
    def __init__(self,downloader=None,pause=1.15):
        self.downloader=downloader or download
        self.last_request=0
        self.pause=pause
        self.stopped=False
        self.catalogs={}
        self.rules={}
        self.cache={}
        self.interrupted=False

    def _request(self,url):
        if self.stopped or self.interrupted:raise ScanError('Пошук скасовано.')
        gap=self.pause-(time.time()-self.last_request)
        if 0<gap<=self.pause:time.sleep(gap)
        if self.stopped or self.interrupted:raise ScanError('Пошук скасовано.')
        self.last_request=time.time()
        value=self.downloader(url)
        if self.stopped or self.interrupted:raise ScanError('Пошук скасовано.')
        return value

    def _get(self,url):
        _check_download_url(url)
        site,path=_relative(url)
        if site not in self.rules or time.time()-self.rules[site][0]>_TTL:
            self.rules[site]=(time.time(),self._request(ROOTS[site]+'/robots.txt'))
        if not allowed_by_robots(self.rules[site][1],url):
            raise ScanError('Правила сайту не дозволяють автоматично читати цю сторінку.')
        return self._request(url)

    def catalog(self,site):
        if site in self.catalogs and 0<=time.time()-self.catalogs[site][0]<_TTL:
            cached=self.catalogs[site][1]
            if site in (1,2):
                # A card accepted during this batch can add new names.
                for url,(yr,labels) in _seed(site).items():
                    if cached.get(url)==(yr,labels):continue
                    old_year,old=cached.get(url,('',()))
                    cached[url]=(yr or old_year,tuple(unique(list(labels)+list(old))))
            return cached
        result=dict(_seed(site))
        if site==1:
            for path in ['/catalog/comics','/catalog/maliopys']:
                for url,v in _public_zenko(self._get(ROOTS[1]+path)).items():
                    result.setdefault(url,v)
        else:
            for slug in _map_items(site,self._get(ROOTS[site]+'/sitemap.xml')):
                url=card_url(site,slug)
                m=re.search(r'-((?:19|20)\d\d)$',slug)
                fallback=slug[:m.start()] if m else slug
                year,aliases=result.get(url,(m.group(1) if m else '',()))
                result[url]=(year,tuple(unique(list(aliases)+[slug,fallback])))
        self.catalogs[site]=(time.time(),result)
        _log('catalog_ready site='+text(site)+' count='+text(len(result)))
        return result

    def fetch_book(self,url):
        url=normalize_book_url(url)
        if url not in self.cache:
            _log('fetch site='+text(_relative(url)[0]))
            item=parse_book(self._get(url),url)
            if len(self.cache)>=45:self.cache.clear()
            self.cache[url]=item
        return self.cache[url]

    def _expand(self,urls,n):
        choices=[]
        missing=0
        for i,u in enumerate(urls):
            try:
                data=self.fetch_book(u)
                choices.append((u,_edition_name(data)))
            except MissingCard:
                missing+=1
            if len(choices)>=n or i>=n+1:break
        if not choices and missing:
            raise ScanError('Знайдені картки більше недоступні. Спробуйте іншу назву чи адресу.')
        return {'choices':choices,'pending':urls[i+1:] if urls else []}

    def run(self,work):
        kind,site=work['kind'],work['site']
        if kind=='more':
            return self._expand(work['urls'],3)
        if kind in ('link','choice'):
            if _relative(work['url'])[0]!=site:raise ScanError(_ERR)
            return {'card':self.fetch_book(work['url'])}
        saved=work.get('saved')
        if saved and _relative(saved)[0]==site:
            try:
                return {'card':self.fetch_book(saved),'saved':True}
            except MissingCard:
                if not work['names']:raise
        names=work['names']
        if not names:raise ScanError('Введіть назву коміксу або посилання на картку серії.')
        year=work.get('year','')
        ranked=_ranks(site,_seed(site),names,year)
        if not ranked or ranked[0][0][0]>1:
            ranked=_ranks(site,self.catalog(site),names,year)
        simplified=False
        if not ranked and site in (1,2):
            variants=_series_variants(names)
            if variants:
                ranked=_ranks(site,self.catalog(site),variants,year)
                simplified=bool(ranked)
        if not ranked:return {'empty':True}
        _log('matches count='+text(len(ranked)))
        exact=ranked[0][0][0]<=1
        automatic=len(ranked)==1 or (exact and ranked[0][0][:4]<ranked[1][0][:4])
        urls=[u for scores,u in ranked]
        result=self._expand(urls,1 if automatic else 2)
        if automatic and result['choices'] and result['choices'][0][0]==urls[0]:
            result['card']=self.cache[urls[0]]
            y=result['card']['custom'].get('ScanUA.Year')
            result['year_differs']=bool(y and year and y!=year)
        result['simplified']=simplified
        result['count']=len(urls)
        return result




def download(url):
    _check_download_url(url)
    limit = MAP_LIMIT if url.endswith('/sitemap.xml') else MAX_BYTES
    step = ('правила доступу' if url.endswith('/robots.txt') else
            ('каталог сайту' if url.endswith('/sitemap.xml') else 'картку видання'))
    response = None
    try:
        req = HttpWebRequest.Create(url)
        req.UserAgent = USER_AGENT
        req.Accept = 'application/xml,text/xml;q=0.9' if url.endswith('/sitemap.xml') else 'text/html,text/plain;q=0.9'
        req.Timeout = req.ReadWriteTimeout = 25000
        req.AllowAutoRedirect = False
        req.AutomaticDecompression = DecompressionMethods.GZip | DecompressionMethods.Deflate
        response = req.GetResponse()
        if int(response.StatusCode) != 200:
            raise ScanError('Сайт повернув HTTP ' + text(int(response.StatusCode)) + '.')
        if response.ContentLength > limit:
            raise ScanError('Відповідь сайту завелика.')
        reader = StreamReader(response.GetResponseStream(), Encoding.UTF8)
        try:
            buffer = Array.CreateInstance(Char, 8192)
            chunks, size = StringBuilder(), 0
            while True:
                count = reader.Read(buffer, 0, buffer.Length)
                if not count:
                    break
                size += count
                if size > limit:
                    raise ScanError('Відповідь сайту завелика.')
                chunks.Append(buffer, 0, count)
            return chunks.ToString().lstrip(u'\ufeff')
        finally:
            reader.Dispose()
    except ScanError:
        raise
    except Exception as error:
        response = getattr(error, 'Response', None)
        if response is not None and hasattr(response, 'StatusCode'):
            code = int(response.StatusCode)
            if code in (404,410) and ('/titles/' in url or '/manga/' in url):
                raise MissingCard('Картка за цим посиланням недоступна. Уточніть назву й повторіть пошук.')
            if code == 429:
                raise ScanError('Сайт тимчасово обмежив запити. Повторіть пошук пізніше.')
            raise ScanError('Не вдалося завантажити ' + step + ' (HTTP ' + text(code) +
                              '). Спробуйте пізніше.')
        raise ScanError('Не вдалося завантажити ' + step +
                          '. Перевірте з’єднання або спробуйте пізніше.\r\n' + text(error))
    finally:
        if response is not None:
            response.Close()


FIELD_LABELS = [
    ('Series','Серія'), ('Title','Назва'), ('Number','Номер'), ('Count','Усього в серії'),
    ('Writer','Автор оригіналу'), ('Penciller','Художник'), ('Publisher','Видавництво'),
    ('Genre','Жанри'), ('Summary','Опис серії'), ('LanguageISO','Мова'), ('Format','Тип'),
    ('Web','Вебсторінка')]
CUSTOM_LABELS = [
    ('ScanUA.OriginalTitle','Оригінальна назва'), ('ScanUA.Year','Рік серії'),
    ('ScanUA.Creators','Автори'), ('ScanUA.Team','Команда'),
    ('ScanUA.TranslationStatus','Статус перекладу'), ('ScanUA.Status','Статус твору'),
    ('ScanUA.Progress','На сайті / усього'), ('ScanUA.IssueCredit','Підпис до випуску'),
    ('ScanUA.Uploaded','Додано на сайт'), ('ScanUA.IssueURL','Адреса випуску'),
    ('ScanUA.CoverURL','Адреса обкладинки'), ('ScanUA.Source','Джерело'),
    ('ScanUA.URL','Адреса серії')]




def empty(value, key=''):
    if key in NUMBER_FIELDS:
        return value is None or int(value) <= 0
    return not text(value).strip()


def current_value(book, kind, key):
    value = book.GetCustomValue(key) if kind == 'custom' else getattr(book, key)
    if kind == 'standard' and key in NUMBER_FIELDS:
        return int(value)
    return None if value is None else text(value)


def plan_changes(book, metadata):
    rows = []
    for kind, labels, values in [('standard', FIELD_LABELS, metadata['fields']),
                                 ('custom', CUSTOM_LABELS, metadata['custom'])]:
        for key, label in labels:
            if key not in values or empty(values[key], key):
                continue
            if kind == 'custom' and not (hasattr(book, 'GetCustomValue') and hasattr(book, 'SetCustomValue')):
                continue
            if kind == 'standard' and not hasattr(book, key):
                continue
            old = current_value(book, kind, key)
            new = values[key]
            if key=='Summary' and metadata.get('short_summary'):
                label='Опис (уривок)'
            rows.append({'kind': kind, 'key': key, 'label': label, 'old': old,
                         'new': new, 'selected': empty(old, key) and old != new})
    return rows


def _set(book, row, value):
    if row['kind'] == 'custom':
        book.SetCustomValue(row['key'], value)
    else:
        setattr(book, row['key'], value)


def apply_changes(book, rows, backup_dir, url):
    rows = [dict(row) for row in rows if row.get('selected') and row['old'] != row['new']]
    if not rows:
        return None
    for row in rows:
        if current_value(book, row['kind'], row['key']) != row['old']:
            raise ScanError('Поле «' + row['label'] + '» змінилося після перегляду. '
                              'Повторіть пошук і звірте дані.')
    Directory.CreateDirectory(backup_dir)
    path = Path.Combine(backup_dir, DateTime.UtcNow.ToString('yyyyMMddTHHmmssZ') +
                        '-' + Guid.NewGuid().ToString('N') + '.json')
    record = {'version': VERSION, 'source': url, 'status': 'before_apply',
              'book_id': text(getattr(book, 'Id', '')),
              'file_path': text(getattr(book, 'FilePath', '')), 'changes': rows}
    File.WriteAllText(path, json_codec().Serialize(record), UTF8Encoding(False))
    touched = []
    try:
        for row in rows:
            touched.append(row)
            _set(book, row, row['new'])
            if current_value(book, row['kind'], row['key']) != row['new']:
                raise ScanError('Не вдалося записати поле «' + row['label'] + '».')
    except Exception as error:
        rollback_errors = []
        for row in reversed(touched):
            try:
                _set(book, row, row['old'])
            except Exception as rollback_error:
                rollback_errors.append(text(rollback_error))
        suffix = ('\nНе всі поля вдалося відновити. Копія: ' + path) if rollback_errors else ''
        raise ScanError(text(error) + suffix)
    # Keep the original snapshot intact, including if the disk becomes full.
    return path


def show_error(owner, error):
    _log('action_error', error)
    detail = text(getattr(error, 'Message', None) or error)
    owner.status.Text = 'Помилка. ' + detail


def _book_text(book, key):
    try:
        return clean(getattr(book, key, ''))
    except Exception as error:
        _log('unavailable_' + key, error)
        return ''


def _basename(path):
    return path.replace('\\', '/').rsplit('/', 1)[-1]


def button(label, handler, width=115):
    result = Button()
    result.Text = label
    result.Size = Size(width, 30)
    result.Margin = Padding(4)
    result.Click += handler
    return result


class FullTextDialog(Form):
    def __init__(self, label, value):
        Form.__init__(self)
        self.Text = label
        self.AutoScaleMode = AutoScaleMode.Font
        self.StartPosition = FormStartPosition.CenterParent
        self.Size, self.MinimumSize = Size(720, 500), Size(480, 320)
        self.Padding = Padding(12)
        content = TextBox()
        content.Multiline, content.ReadOnly = True, True
        content.ScrollBars = ScrollBars.Vertical
        content.Dock = DockStyle.Fill
        content.Text = text(value).replace('\r\n', '\n').replace('\n', '\r\n')
        close = Button()
        close.Text, close.Dock, close.Height = 'Закрити', DockStyle.Bottom, 32
        close.Click += self.on_done
        self.Controls.Add(content)
        self.Controls.Add(close)
        self.AcceptButton = close
        self.CancelButton = close

    def on_done(self, sender, event):
        self.Close()


def _book_key(book):
    try:
        path = text(getattr(book, 'FilePath', ''))
        if path:
            return 'path:' + path.lower()
    except Exception:
        pass
    return 'id:' + (_book_text(book, 'Id') or text(id(book)))


def _different(books, known=None):
    seen = set(known or [])
    result = []
    for book in books:
        if book is None:
            continue
        key = _book_key(book)
        if key not in seen:
            result.append(book)
            seen.add(key)
    return result


def _fetch_cover(job):
    if job.stopped or not _is_cover_url(job.url):
        return None
    req = HttpWebRequest.Create(job.url)
    req.UserAgent = USER_AGENT
    req.Accept = 'image/jpeg,image/png,image/webp'
    req.Timeout = req.ReadWriteTimeout = 15000
    req.AllowAutoRedirect = False
    response = None
    output = MemoryStream()
    job.request = req
    try:
        if job.stopped:
            return None
        response = req.GetResponse()
        if int(response.StatusCode) != 200 or response.ContentLength > _COVER_LIMIT:
            raise ScanError('cover_response')
        stream = response.GetResponseStream()
        block = Array.CreateInstance(Byte, 32768)
        while not job.stopped:
            count = stream.Read(block, 0, block.Length)
            if not count:
                return output.ToArray()
            if output.Length + count > _COVER_LIMIT:
                raise ScanError('cover_too_large')
            output.Write(block, 0, count)
    except Exception as error:
        if response is None:
            response = getattr(error, 'Response', None)
        raise
    finally:
        job.request = None
        output.Dispose()
        if response is not None:
            response.Close()


def _image_kind(data):
    # Reject oversized raster dimensions before asking the native decoder
    # to allocate a bitmap. Only the three formats used by the site.
    n = data.Length
    if n < 30 or n > _COVER_LIMIT:
        raise ScanError('cover_size')
    def le(i, k):
        return sum(int(data[i+j]) << (j*8) for j in range(k))
    def big(i, k):
        return sum(int(data[i+j]) << ((k-j-1)*8) for j in range(k))
    width = height = 0
    if big(0,4) == 0x89504e47 and big(4,4) == 0x0d0a1a0a:
        kind = 'png'
        width, height = big(16,4), big(20,4)
    elif big(0,2) == 0xffd8:
        kind = 'jpg'
        pos = 2
        while pos+9 < n and data[pos] == 255:
            marker = int(data[pos+1])
            if marker == 255:
                pos += 1
                continue
            if marker in (0xc0,0xc1,0xc2,0xc3,0xc5,0xc6,0xc7,0xc9,0xca,0xcb,0xcd,0xce,0xcf):
                width, height = big(pos+7,2), big(pos+5,2)
                break
            length = big(pos+2,2)
            if marker in (0xd9,0xda) or length < 2:
                break
            pos += length + 2
    elif Encoding.ASCII.GetString(data,0,4) == 'RIFF' and Encoding.ASCII.GetString(data,8,4) == 'WEBP':
        kind = 'webp'
        fmt = Encoding.ASCII.GetString(data,12,4)
        if fmt == 'VP8X':
            width, height = 1+le(24,3), 1+le(27,3)
        elif fmt == 'VP8 ':
            width, height = le(26,2) & 16383, le(28,2) & 16383
        elif fmt == 'VP8L':
            bits = le(21,4)
            width, height = 1+(bits & 16383), 1+((bits >> 14) & 16383)
    if not width or not height or max(width, height) > 12000 or width*height > 24000000:
        raise ScanError('cover_format')
    return kind


def _decode_cover(data):
    if _image_kind(data) == 'webp':
        from cYo.Projects.ComicRack.Engine.IO.Provider import WebpImage
        return WebpImage.DecodeFromBytes(data, data.Length)
    stream = MemoryStream(data, False)
    original = None
    try:
        original = Image.FromStream(stream)
        return Bitmap(original)
    finally:
        if original is not None:
            original.Dispose()
        stream.Dispose()


class CoverJob(object):
    """Each result belongs to just one preview. Never block the metadata worker."""
    def __init__(self, url, complete, fallback=''):
        self.fallback = fallback
        self.url, self.complete = url, complete
        self.request, self.stopped = None, False
        self.worker = BackgroundWorker()
        self.worker.DoWork += self.load
        self.worker.RunWorkerCompleted += self.finish

    def stop(self):
        self.stopped = True
        self.complete = None
        request = self.request
        if request is not None:
            try:
                request.Abort()
            except Exception:
                pass

    def load(self, sender, event):
        for url in (self.url, self.fallback):
            if self.stopped or not url:
                break
            self.url = url
            try:
                data = _fetch_cover(self)
                if data is not None and not self.stopped:
                    event.Result = _decode_cover(data)
                return
            except Exception:
                if self.stopped or not self.fallback or url == self.fallback:
                    raise
                _log('cover_smaller')

    def finish(self, sender, event):
        try:
            img = event.Result if event.Error is None else None
            if self.stopped or self.complete is None:
                if img is not None:
                    img.Dispose()
                return
            if event.Error is not None:
                _log('cover_error', event.Error)
            self.complete(self, img)
        finally:
            self.complete = None
            self.worker.Dispose()


def _side_space(screen, minimum):
    space = screen.Width - minimum - 24
    if space < 184:
        return 0
    return min(420, max(250, int(screen.Width*0.26)), space)


class CoverWindow(Form):
    def __init__(self):
        Form.__init__(self)
        self.Name = 'ScanUACoverWindow'
        self.ShowInTaskbar = self.ShowIcon = False
        self.StartPosition = FormStartPosition.Manual
        self.FormBorderStyle = FormBorderStyle.SizableToolWindow
        self.MinimumSize = Size(176, 240)
        self.Padding = Padding(5)
        self.BackColor = Color.FromArgb(30, 32, 36)
        self.picture = PictureBox()
        self.picture.Dock = DockStyle.Fill
        self.picture.SizeMode = PictureBoxSizeMode.Zoom
        self.picture.TabStop = False
        self.message = Label()
        self.message.Dock = DockStyle.Fill
        self.message.Padding = Padding(12)
        self.message.UseMnemonic = False
        self.message.TextAlign = ContentAlignment.MiddleCenter
        self.message.ForeColor = Color.WhiteSmoke
        self.Controls.Add(self.picture)
        self.Controls.Add(self.message)

    def place(self, parent):
        area = Screen.FromControl(parent).WorkingArea
        side = _side_space(area, parent.MinimumSize.Width)
        width = side or min(293, area.Width//2)
        right = area.Right - parent.Right - 16
        left = parent.Left - area.Left - 16
        if side and max(left, right) < side and parent.WindowState == FormWindowState.Normal:
            # The preview may have been enabled after a centered launch.
            _position(parent, parent)
            right = area.Right - parent.Right - 16
            left = parent.Left - area.Left - 16
        if max(left, right) >= 184:
            width = min(width, max(left, right))
            x = parent.Right+8 if right >= width else parent.Left-8-width
        else:
            # A maximized scraper (or a narrow monitor) has no free side.
            # Keep the floating window movable and the toolbar reachable.
            x = area.Right - width - 8
        height = min(area.Height-16, int(width*1.5)+28)
        self.Size = Size(width, height)
        y = max(area.Top+8, min(parent.Top+(parent.Height-height)//2,area.Bottom-height-8))
        self.Location = Point(x, y)

    def display(self, img=None, message=''):
        old = self.picture.Image
        self.picture.Image = img
        if old is not None and old is not img:
            old.Dispose()
        self.message.Text = message
        self.message.Visible = img is None
        self.picture.Visible = img is not None


class ScrapeDialog(Form):
    def __init__(self, books, backup_dir):
        Form.__init__(self)
        self.client, self.backup_dir = ScanClient(), backup_dir
        self.rows, self.metadata = [], None
        self.queue, self.position = [], 0
        self.saving = False
        self.detail_window = None
        self.pending_close = False
        self.cover_window = self.cover_job = None
        self.setting_source = self.change_issue = self.restart = False
        self.initial_number = self.request_number = ''
        self.base_card = None
        self.started = self.setting_query = self.filling = False
        self.matches, self.remaining = [], []
        self.ShowInTaskbar = True
        self.Name = 'ScanUAWindow'
        self.Size, self.MinimumSize = Size(980, 716), Size(800, 600)
        self.AutoScaleMode = AutoScaleMode.Font
        self.StartPosition = FormStartPosition.CenterParent
        self.Padding = Padding(12)
        self.SuspendLayout()

        layout = TableLayoutPanel()
        layout.Dock = DockStyle.Fill
        layout.ColumnCount, layout.RowCount = 1, 10
        for height in (40, 32, 38, 40, 38, 38, 54):
            layout.RowStyles.Add(RowStyle(SizeType.Absolute, height))
        layout.RowStyles.Add(RowStyle(SizeType.Percent, 100))
        layout.RowStyles.Add(RowStyle(SizeType.Absolute, 30))
        layout.RowStyles.Add(RowStyle(SizeType.Absolute, 44))
        layout.ColumnStyles.Add(ColumnStyle(SizeType.Percent, 100))
        self.Controls.Add(layout)

        header = TableLayoutPanel()
        header.Dock, header.ColumnCount = DockStyle.Fill, 2
        header.ColumnStyles.Add(ColumnStyle(SizeType.Percent, 100))
        header.ColumnStyles.Add(ColumnStyle(SizeType.Absolute, 160))
        self.caption = Label()
        self.caption.UseMnemonic = False
        self.caption.Dock, self.caption.AutoEllipsis = DockStyle.Fill, True
        self.caption.TextAlign = ContentAlignment.MiddleLeft
        header.Controls.Add(self.caption, 0, 0)
        self.pick = button('Вибрати файл…', self.on_pick, 150)
        header.Controls.Add(self.pick, 1, 0)
        layout.Controls.Add(header, 0, 0)

        prefs = _options()
        switches = TableLayoutPanel()
        switches.Name = 'ScanUAOptions'
        switches.Dock, switches.Margin = DockStyle.Fill, Padding(0)
        switches.ColumnCount, switches.RowCount = 3, 1
        switches.ColumnStyles.Add(ColumnStyle(SizeType.AutoSize))
        switches.ColumnStyles.Add(ColumnStyle(SizeType.AutoSize))
        switches.ColumnStyles.Add(ColumnStyle(SizeType.Percent, 100))
        switches.RowStyles.Add(RowStyle(SizeType.Percent, 100))
        self.show_cover = CheckBox()
        self.show_direct = CheckBox()
        for i, (box, key, label) in enumerate((
                (self.show_cover, 'cover', 'Показувати обкладинку'),
                (self.show_direct, 'direct', 'Пункт «ScanUA» над «Автоматизацією»'))):
            box.Name = 'ScanUAOption_' + key
            box.Text = label
            box.AutoSize = True
            box.Anchor = AnchorStyles.Left
            box.Margin = Padding(4, 2, 18, 2)
            box.Checked = prefs[key]
            box.CheckedChanged += self.on_option
            switches.Controls.Add(box, i, 0)
        self.log_link = LinkLabel()
        self.log_link.Text = 'Журнал запуску'
        self.log_link.AutoSize = True
        self.log_link.Anchor = AnchorStyles.Right
        self.log_link.Margin = Padding(4, 2, 10, 2)
        self.log_link.LinkClicked += self.on_log
        switches.Controls.Add(self.log_link, 2, 0)
        layout.Controls.Add(switches, 0, 1)

        site_row=TableLayoutPanel()
        site_row.Dock,site_row.ColumnCount=DockStyle.Fill,3
        site_row.ColumnStyles.Add(ColumnStyle(SizeType.Absolute,100))
        site_row.ColumnStyles.Add(ColumnStyle(SizeType.Absolute,196))
        site_row.ColumnStyles.Add(ColumnStyle(SizeType.Percent,100))
        site_label=Label()
        site_label.Text,site_label.Dock='Джерело:',DockStyle.Fill
        site_label.TextAlign=ContentAlignment.MiddleLeft
        self.source=ComboBox()
        self.source.AccessibleName='Джерело даних'
        self.source.DropDownStyle=ComboBoxStyle.DropDownList
        self.source.Dock,self.source.Margin=DockStyle.Fill,Padding(4,7,4,4)
        for site in SITES:self.source.Items.Add(site)
        self.source.SelectedIndex=_CURRENT
        self.hint=Label()
        self.hint.Dock,self.hint.TextAlign=DockStyle.Fill,ContentAlignment.MiddleLeft
        site_row.Controls.Add(site_label,0,0)
        site_row.Controls.Add(self.source,1,0)
        site_row.Controls.Add(self.hint,2,0)
        layout.Controls.Add(site_row,0,2)


        query_row = TableLayoutPanel()
        query_row.Dock, query_row.ColumnCount = DockStyle.Fill, 3
        query_row.ColumnStyles.Add(ColumnStyle(SizeType.Absolute, 100))
        query_row.ColumnStyles.Add(ColumnStyle(SizeType.Percent, 100))
        query_row.ColumnStyles.Add(ColumnStyle(SizeType.Absolute, 190))
        query_label = Label()
        query_label.Text, query_label.Dock = 'Пошук:', DockStyle.Fill
        query_label.TextAlign = ContentAlignment.MiddleLeft
        self.query = TextBox()
        self.query.AccessibleName = 'Назва для пошуку'
        self.query.Dock, self.query.Margin = DockStyle.Fill, Padding(4, 7, 4, 4)
        self.search = button('Знайти', self.on_search, 180)
        query_row.Controls.Add(query_label, 0, 0)
        query_row.Controls.Add(self.query, 1, 0)
        query_row.Controls.Add(self.search, 2, 0)
        layout.Controls.Add(query_row, 0, 3)

        edition_row = TableLayoutPanel()
        edition_row.Dock, edition_row.ColumnCount = DockStyle.Fill, 3
        edition_row.ColumnStyles.Add(ColumnStyle(SizeType.Absolute, 100))
        edition_row.ColumnStyles.Add(ColumnStyle(SizeType.Percent, 100))
        edition_row.ColumnStyles.Add(ColumnStyle(SizeType.Absolute, 190))
        edition_label = Label()
        edition_label.Text, edition_label.Dock = 'Серія:', DockStyle.Fill
        edition_label.TextAlign = ContentAlignment.MiddleLeft
        self.edition = ComboBox()
        self.edition.AccessibleName = 'Знайдені серії'
        self.edition.DropDownStyle = ComboBoxStyle.DropDownList
        self.edition.Dock, self.edition.Margin = DockStyle.Fill, Padding(4, 7, 4, 4)
        self.edition.MaxDropDownItems = 12
        self.more = button('Інші серії', self.on_more, 180)
        edition_row.Controls.Add(edition_label, 0, 0)
        edition_row.Controls.Add(self.edition, 1, 0)
        edition_row.Controls.Add(self.more, 2, 0)
        layout.Controls.Add(edition_row, 0, 4)

        issue_row=TableLayoutPanel()
        issue_row.Dock,issue_row.ColumnCount=DockStyle.Fill,2
        issue_row.ColumnStyles.Add(ColumnStyle(SizeType.Absolute,100))
        issue_row.ColumnStyles.Add(ColumnStyle(SizeType.Percent,100))
        issue_label=Label()
        issue_label.Text,issue_label.Dock='Випуск:',DockStyle.Fill
        issue_label.TextAlign=ContentAlignment.MiddleLeft
        self.issue=ComboBox()
        self.issue.AccessibleName='Випуск і підпис перекладу'
        self.issue.DropDownStyle=ComboBoxStyle.DropDownList
        self.issue.Dock,self.issue.Margin=DockStyle.Fill,Padding(4,7,4,4)
        issue_row.Controls.Add(issue_label,0,0)
        issue_row.Controls.Add(self.issue,1,0)
        layout.Controls.Add(issue_row,0,5)


        self.status = TextBox()
        self.status.Multiline, self.status.ReadOnly = True, True
        self.status.ScrollBars = ScrollBars.Vertical
        self.status.TabStop = False
        self.status.Dock = DockStyle.Fill
        layout.Controls.Add(self.status, 0, 6)

        self.grid = DataGridView()
        self.grid.Dock = DockStyle.Fill
        self.grid.AllowUserToAddRows = self.grid.AllowUserToDeleteRows = False
        self.grid.RowHeadersVisible = False
        self.grid.SelectionMode = DataGridViewSelectionMode.FullRowSelect
        self.grid.MultiSelect = False
        self.grid.EditMode = DataGridViewEditMode.EditOnKeystrokeOrF2
        self.grid.AutoSizeColumnsMode = DataGridViewAutoSizeColumnsMode.Fill
        self.grid.RowTemplate.Height = 36
        flag = DataGridViewCheckBoxColumn()
        flag.Name, flag.HeaderText, flag.FillWeight = 'apply', '✓', 8
        flag.MinimumWidth = 40
        flag.SortMode = DataGridViewColumnSortMode.NotSortable
        self.grid.Columns.Add(flag)
        for name, label, weight in [('field', 'Поле', 34), ('old', 'Зараз', 50), ('new', 'З ScanUA', 60)]:
            column = DataGridViewTextBoxColumn()
            column.Name, column.HeaderText, column.FillWeight = name, label, weight
            column.ReadOnly = True
            column.SortMode = DataGridViewColumnSortMode.NotSortable
            self.grid.Columns.Add(column)
        self.grid.CellDoubleClick += self.on_full_text
        preview_panel = Panel()
        preview_panel.Dock = DockStyle.Fill
        self.empty_view = Label()
        self.empty_view.Dock = DockStyle.Fill
        self.empty_view.UseMnemonic = False
        self.empty_view.BackColor = SystemColors.Window
        self.empty_view.ForeColor = SystemColors.WindowText
        self.empty_view.TextAlign = ContentAlignment.MiddleCenter
        preview_panel.Controls.Add(self.grid)
        preview_panel.Controls.Add(self.empty_view)
        layout.Controls.Add(preview_panel, 0, 7)

        self.note = Label()
        self.note.Dock, self.note.TextAlign = DockStyle.Fill, ContentAlignment.MiddleLeft
        self.note.AutoEllipsis = True
        layout.Controls.Add(self.note, 0, 8)

        bottom = TableLayoutPanel()
        bottom.Dock, bottom.ColumnCount = DockStyle.Fill, 2
        bottom.Margin = Padding(0)
        bottom.RowCount = 1
        bottom.RowStyles.Add(RowStyle(SizeType.Percent, 100))
        bottom.ColumnStyles.Add(ColumnStyle(SizeType.Percent, 100))
        bottom.ColumnStyles.Add(ColumnStyle(SizeType.Absolute, 420))
        self.overwrite = CheckBox()
        self.overwrite.Text = 'Замінювати наявні дані'
        self.overwrite.AutoSize = True
        self.overwrite.Anchor = AnchorStyles.Left
        self.overwrite.CheckedChanged += self.on_overwrite
        bottom.Controls.Add(self.overwrite, 0, 0)
        actions = FlowLayoutPanel()
        actions.Margin = Padding(0)
        actions.Dock, actions.FlowDirection, actions.WrapContents = DockStyle.Fill, FlowDirection.RightToLeft, False
        self.stop = button('Завершити', self.on_stop)
        self.skip = button('Пропустити', self.on_skip)
        self.save = button('Застосувати', self.on_save, 135)
        self.save.Enabled = False
        for action in (self.stop, self.skip, self.save):
            actions.Controls.Add(action)
        bottom.Controls.Add(actions, 1, 0)
        layout.Controls.Add(bottom, 0, 9)
        self.source.SelectedIndexChanged += self.on_source
        self.issue.SelectedIndexChanged += self.on_issue
        self.query.TextChanged += self.on_query_changed
        self.edition.SelectedIndexChanged += self.on_edition
        self.AcceptButton = self.search
        self.CancelButton = self.stop

        self.worker = BackgroundWorker()
        self.worker.DoWork += self.download_in_background
        self.worker.RunWorkerCompleted += self.download_completed
        self.FormClosing += self.on_closing
        self.FormClosed += self.on_closed
        self.Shown += self.on_shown
        self.start_batch(books)
        self.ResumeLayout(True)

    def start_batch(self, books):
        self.queue = list(books)
        self.position = 0
        self.next_book()

    def next_book(self):
        # The target is a snapshot from the command. A later click in ComicRack
        # must never redirect a pending preview or a background download.
        book = self.queue.pop(0)
        self.position += 1
        self.book = book
        self.target = _book_key(book)
        self.was_in_library = bool(getattr(book, 'IsInContainer', False))
        self.reset_matches()
        filename = _basename(_book_text(book, 'FilePath'))
        self.queries,self.initial_number,self.year_hint=book_query(book)
        self.saved_url=previous_link(book)
        self.move_source(_relative(self.saved_url)[0] if self.saved_url else _CURRENT)
        self.initial = self.queries[0] if self.queries else ''
        self.setting_query = True
        try:
            self.query.Text = self.initial
        finally:
            self.setting_query = False
        self.caption.Text = filename or self.query.Text or 'Комікс'
        self.hint.Text = 'Виберіть сайт або вставте адресу серії в поле пошуку.'
        self.status.Text = 'Готую пошук…'
        if not self.was_in_library:
            self.note.Text = 'Запис може бути тимчасовим. Щоб зберегти дані, додайте комікс до бібліотеки.'
        elif filename.lower().endswith('.pdf'):
            self.note.Text = 'Відомості зберігаються в бібліотеці ComicRack. Сам PDF залишається без змін.'
        else:
            self.note.Text = 'Двічі клацніть значення, щоб переглянути його повністю.'
        self.update_position()
        _log('target ' + ('library' if self.was_in_library else 'standalone') + ' pos=' + text(self.position))

        if self.started:
            self.auto_search()

    def update_position(self):
        self.Text = ('ScanUA v.' + VERSION + '. by © BogDIC — ' + text(self.position) +
                     '/' + text(self.position + len(self.queue)))
        self.skip.Enabled = not self.worker.IsBusy and not self.saving

    def show_blank(self, message):
        self.grid.Visible = False
        self.empty_view.Text = message
        self.empty_view.Visible = True

    def clear_preview(self, keep_cover=False):
        if not keep_cover:
            self.clear_cover()
        if self.detail_window is not None and not self.detail_window.IsDisposed:
            self.detail_window.Close()
        self.detail_window = None
        self.save.Enabled = False
        self.rows, self.metadata = [], None
        self.grid.Rows.Clear()
        self.overwrite.Checked = False
        self.show_blank('Тут з’являться відомості про вибране видання.')

    def receive(self, books):
        keys = [self.target] + [_book_key(b) for b in self.queue]
        new = _different(books, keys)
        if not new:
            _log('restore')
            return
        free = (not self.queue and not self.worker.IsBusy and not self.saving and
                not self.metadata and not self.matches and self.query.Text == self.initial)
        if free and self.target not in [_book_key(b) for b in books]:
            self.start_batch(new)
            return
        self.queue.extend(new)
        self.update_position()
        self.hint.Text = ('У черзі ще ' + text(len(self.queue)) +
                          '. Для переходу натисніть «Застосувати» або «Пропустити».')
        _log('queued_books=' + text(len(new)))

    def on_shown(self, sender, event):
        _log('shown')
        self.foreground()
        self.started = True
        self.auto_search()

    def foreground(self):
        if self.IsDisposed or self.Disposing:
            return
        try:
            self.BringToFront()
            self.Activate()
            if self.query.Enabled:
                self.query.Focus()
                self.query.SelectAll()
        except Exception as error:
            _log('focus_error', error)

    def reset_matches(self):
        self.set_issue_list()
        self.clear_preview()
        self.matches = []
        self.remaining = []
        self.last_saved = False
        self.fill_list('')

    def fill_list(self, selected):
        self.filling = True
        try:
            self.edition.Items.Clear()
            current = -1
            for i, (url, label) in enumerate(self.matches):
                self.edition.Items.Add(label)
                if url == selected:
                    current = i
            if current == -1 and self.matches:
                self.edition.Items.Add('Виберіть серію зі списку…')
                current = len(self.matches)
            self.edition.SelectedIndex = current
            self.more.Text = ('Показати ще (' + text(len(self.remaining)) + ')'
                              if self.remaining else 'Інші серії')
        finally:
            self.filling = False
        self.toggle_inputs()

    def toggle_inputs(self):
        free = not self.worker.IsBusy and not self.saving
        self.skip.Enabled = free and (not self.last_saved or bool(self.queue))
        self.search.Enabled = self.query.Enabled = free
        self.edition.Enabled = free and bool(self.matches)
        self.issue.Enabled = free and bool(self.base_card and self.base_card['issues'])
        self.more.Enabled = free and bool(self.remaining)
        self.save.Enabled = free and bool(self.rows)
        self.grid.Enabled = self.overwrite.Enabled = free and bool(self.rows)

    def on_query_changed(self, sender, event):
        if self.setting_query or self.worker.IsBusy:
            return
        if self.matches or self.remaining or self.metadata or self.last_saved:
            self.reset_matches()
        self.show_blank('Введіть назву або вставте адресу картки серії.')
        self.status.Text = 'Натисніть «Знайти» або Enter, щоб розпочати пошук.'

    def move_source(self,site):
        self.setting_source=True
        try:self.source.SelectedIndex=site
        finally:self.setting_source=False

    def on_source(self,sender,event):
        global _CURRENT
        if self.setting_source or self.pending_close or self.source.SelectedIndex<0:return
        _CURRENT=self.source.SelectedIndex
        if self.worker.IsBusy:
            self.reset_matches()
            self.restart=True
            self.client.interrupted=True
            self.status.Text='Змінюю джерело. Попередній результат не буде застосовано.'
            return
        self.changed_search()

    def changed_search(self):
        self.reset_matches()
        if _is_link(clean(self.query.Text)):
            self.query.Text=self.initial
        if self.query.Text==self.initial:self.auto_search()
        else:self.on_search(None,None)

    def auto_search(self):
        if self.pending_close or self.worker.IsBusy:return
        self.request_number=self.initial_number
        names=book_query(self.book,True)[0] if self.source.SelectedIndex==2 else self.queries
        self.begin({'kind':'auto','names':names,'saved':self.saved_url,'year':self.year_hint})

    def on_search(self,sender,event):
        if self.worker.IsBusy:return
        try:
            value=clean(self.query.Text)
            if _is_link(value):
                url=normalize_book_url(value)
                self.move_source(_relative(url)[0])
                self.request_number=self.initial_number
                self.begin({'kind':'link','url':url})
                return
            if not _qclean(value):
                raise ScanError('Введіть назву або адресу картки серії.')
            self.request_number=_split_name(value)[1] or self.initial_number
            y=_YEAR.search(value)
            self.begin({'kind':'search','names':[value],'year':y.group(1) if y else self.year_hint})
        except Exception as error:
            show_error(self,error)

    def set_issue_list(self,card=None):
        self.change_issue=True
        self.base_card=card
        try:
            self.issue.Items.Clear()
            if card is None:
                self.issue.Enabled=False
                return ''
            issues=card['issues']
            self.issue.Items.Add('Лише відомості про серію' if issues else 'Відомості про твір')
            for choice in issues:self.issue.Items.Add(choice[1])
            matched=[i+1 for i,choice in enumerate(issues) if choice[0]==self.request_number]
            # Recall an explicit earlier choice only if the site still lists the exact
            # issue under the same series and it agrees with the requested number.
            saved=[]
            if self.saved_url==card['url'] and issues and hasattr(self.book,'GetCustomValue'):
                try:
                    old=self.book.GetCustomValue('ScanUA.IssueURL')
                    saved=[i+1 for i,row in enumerate(issues) if row[3]==old and
                           (not self.request_number or row[0]==self.request_number)]
                except Exception:pass
            self.issue.SelectedIndex=saved[0] if len(saved)==1 else (matched[0] if len(matched)==1 else 0)
            self.issue.Enabled=bool(issues)
        finally:
            self.change_issue=False
        if len(saved)==1:return 'Відновлено збережений варіант випуску. Перевірте вибрані поля.'
        if len(matched)>1:return 'Цей номер має кілька варіантів. Виберіть потрібний у списку «Випуск». Поки що показано дані серії.'
        if self.request_number and not matched and self.source.SelectedIndex==0:
            return 'У відкритому списку немає №'+self.request_number+'. Завантажено лише дані серії. Список сайту може бути неповним.'
        if matched:return 'Знайдено випуск №'+self.request_number+'. Перевірте підпис перекладу й вибрані поля.'
        if issues:return 'Можна вибрати випуск зі списку. Показано лише дані серії.'
        return ''

    def on_issue(self,sender,event):
        if self.change_issue or self.worker.IsBusy or self.base_card is None:return
        i=self.issue.SelectedIndex
        if i<0:return
        try:
            # The issue rows refer to the same series artwork. Keep the
            # existing picture and avoid another request on translator changes.
            self.clear_preview(keep_cover=True)
            self.preview(with_issue(self.base_card,self.base_card['issues'][i-1] if i else None), keep_cover=True)
            self.status.Text=('Перевірте вибраний випуск і позначені поля.' if i else
                              'Показано дані серії без номера й команди окремого випуску.')
        except Exception as error:
            self.clear_preview()
            show_error(self,error)


    def on_edition(self, sender, event):
        if self.filling or self.worker.IsBusy or self.pending_close:
            return
        i = self.edition.SelectedIndex
        if 0 <= i < len(self.matches):
            url = self.matches[i][0]
            if self.metadata is None or self.metadata['url'] != url:
                self.begin({'kind':'choice','url':url})

    def on_more(self, sender, event):
        if self.remaining and not self.worker.IsBusy:
            self.begin({'kind':'more', 'urls':list(self.remaining)})

    def on_pick(self, sender, event):
        _log('window_picker')
        try:
            books = _pick_books(self)
            if books:
                self.receive(books)
                self.foreground()
        except Exception as error:
            show_error(self, error)

    def begin(self, work):
        if self.worker.IsBusy or self.saving or self.pending_close:
            return
        work['site']=self.source.SelectedIndex
        kind = work['kind']
        if kind in ('auto','search','link'):
            self.reset_matches()
        elif kind == 'choice':
            self.set_issue_list()
            self.clear_preview()
        self.job = kind
        if not self.metadata:
            self.show_blank('Шукаю відомості про комікс…')
        self.status.Text = (SITES[work['site']] + '   ·   ' +
                            ('Завантажую інші варіанти…' if kind=='more' else 'Шукаю дані серії…'))
        _log('lookup_' + kind)
        try:
            self.worker.RunWorkerAsync(work)
            self.toggle_inputs()
        except Exception as error:
            self.failed_request()
            show_error(self, error)

    def download_in_background(self, sender, event):
        # The worker only gets immutable selection data, never a ComicBook
        # instance or UI controls. Keep network errors separate from no hit.
        try:
            event.Result = self.client.run(event.Argument)
        except ScanError as error:
            _log('lookup_error',error)
            event.Result = {'problem':text(error)}

    def download_completed(self, sender, event):
        if self.IsDisposed or self.Disposing or self.pending_close:
            self.worker.Dispose()
            return
        if self.restart:
            self.restart=False
            self.client.interrupted=False
            self.changed_search()
            return
        self.toggle_inputs()
        if event.Error is not None:
            self.failed_request()
            show_error(self, event.Error)
            return
        try:
            result = event.Result
            if 'problem' in result:
                self.failed_request()
                self.status.Text = 'Помилка. ' + result['problem']
                return
            if result.get('empty'):
                self.status.Text = (SITES[self.source.SelectedIndex] + '   ·   Інформації за цією назвою не знайдено.\r\n'
                                    'Уточніть назву, виберіть інше джерело або вставте адресу картки серії.')
                if self.source.SelectedIndex==1:
                    self.status.Text='Зенко   ·   У покажчику назв збігів не знайдено.\r\nЧастина серій не відображається в каталозі без входу.'
                    self.show_blank('Вставте в поле «Пошук» адресу серії з Зенко й натисніть «Знайти».\r\n'
                                    'Приклад — https://zenko.online/titles/2746\r\n\r\n'
                                    'Після застосування даних ScanUA запам’ятає назви цієї серії.')
                elif self.source.SelectedIndex==2:
                    self.status.Text='FAUST   ·   У покажчику назв збігів не знайдено.\r\nСпробуйте українську назву або вставте адресу картки серії.'
                    self.show_blank('Вставте в поле «Пошук» адресу картки FAUST й натисніть «Знайти».\r\n'
                                    'Після застосування даних ScanUA запам’ятає назви з картки.')
                else:
                    self.show_blank('Спробуйте коротшу назву без номера випуску.')
                _log('no_match')
                self.query.Focus()
                self.query.SelectAll()
                return
            if self.job == 'more':
                selected = self.metadata['url'] if self.metadata else ''
                self.matches.extend(result['choices'])
                self.remaining = result['pending']
                self.fill_list(selected)
                self.status.Text = 'Нових серій у списку: ' + text(len(result['choices'])) + '. Виберіть потрібну.'
                return
            card = result.get('card')
            if self.job == 'choice' and card:
                self.matches = [(u, _edition_name(card) if u==card['url'] else label)
                                for u,label in self.matches]
            else:
                self.matches = result.get('choices', [])
                self.remaining = result.get('pending', [])
                if card and not self.matches:
                    self.matches = [(card['url'],_edition_name(card))]
            self.fill_list(card['url'] if card else '')
            if not card:
                self.status.Text = 'Знайдено кілька серій. Перевірте назву й рік.'
                self.show_blank('Виберіть серію зі списку вгорі, щоб переглянути дані.')
                self.edition.Focus()
                _log('selection_needed')
                return
            info=self.set_issue_list(card)
            ix=self.issue.SelectedIndex
            self.preview(with_issue(card,card['issues'][ix-1] if ix>0 else None))
            if result.get('year_differs'):
                self.status.Text='Рік серії відрізняється. Перевірте вибрану картку. '+info
            elif info:self.status.Text=info
            elif result.get('saved'):
                self.status.Text='Завантажено за збереженою адресою. Для пошуку інших серій натисніть «Знайти».'
            elif result.get('count',0)>1:
                self.status.Text='Перевірте вибрану серію. Є інші варіанти.'
            else:self.status.Text='Отримано дані твору. Перевірте позначені поля й натисніть «Застосувати».'
            if self.source.SelectedIndex in (1,2):
                notes=[]
                if result.get('simplified'):notes.append('Збіг за спрощеною назвою.')
                if result.get('year_differs'):notes.append('Рік серії відрізняється від року в записі чи назві файлу.')
                if card.get('short_summary'):notes.append('Зенко надав скорочений опис.')
                if notes:self.status.Text=' '.join(notes)+' Перевірте вибрані поля.'
        except Exception as error:
            self.clear_preview()
            self.failed_request()
            show_error(self, error)

    def failed_request(self):
        if not self.metadata:
            self.show_blank('Не вдалося отримати дані. Зміни не внесено.')
        if self.job == 'choice':
            self.fill_list('')
        self.toggle_inputs()

    def preview(self, card, keep_cover=False):
        self.metadata = card
        self.rows = plan_changes(self.book, card)
        self.grid.Rows.Clear()
        for row in self.rows:
            selected = row['old'] != row['new'] and (self.overwrite.Checked or row['selected'])
            old = '' if empty(row['old'], row['key']) else text(row['old'])
            new = text(row['new'])
            index = self.grid.Rows.Add()
            grid_row = self.grid.Rows[index]
            grid_row.Cells[0].Value = bool(selected)
            grid_row.Cells[1].Value = row['label']
            grid_row.Cells[2].Value = old.replace('\n', ' ')[:500]
            grid_row.Cells[3].Value = new.replace('\n', ' ')[:500]
            for cell in grid_row.Cells:
                cell.ToolTipText = row['key'] if row['kind'] == 'custom' else row['label']
        self.grid.CurrentCell = None
        self.empty_view.Visible = False
        self.grid.Visible = True
        self.toggle_inputs()
        _log('preview fields=' + text(len(self.rows)))
        if not keep_cover:
            self.refresh_cover()

    def on_log(self, sender, event):
        try:
            _menu_log(self)
        except Exception as error:
            show_error(self, error)

    def on_option(self, sender, event):
        if self.pending_close or self.Disposing or self.IsDisposed:
            return
        if sender == self.show_direct:
            if _automation is not None:
                _automation.set_direct(self.show_direct.Checked)
        else:
            self.refresh_cover()
        try:
            _store_options(self.show_cover.Checked, self.show_direct.Checked)
        except Exception as error:
            _log('options_save_error', error)
            self.note.Text = 'Не вдалося зберегти налаштування. Вони діятимуть до закриття вікна.'

    def clear_cover(self):
        job, self.cover_job = self.cover_job, None
        if job is not None:
            job.stop()
        win = self.cover_window
        if win is not None and not win.IsDisposed and not win.Disposing:
            win.display()
            win.Hide()

    def cover_closed(self, sender, event):
        if self.cover_window != sender:
            return
        self.cover_window = None
        if not sender.picture.IsDisposed:
            sender.display()
        if event.CloseReason == CloseReason.UserClosing and not self.pending_close:
            self.show_cover.Checked = False

    def refresh_cover(self):
        self.clear_cover()
        if self.pending_close or not self.show_cover.Checked or not self.metadata:
            return
        try:
            url = self.metadata.get('custom', {}).get('ScanUA.CoverURL', '')
            win = self.cover_window
            if win is None or win.IsDisposed:
                win = self.cover_window = CoverWindow()
                win.FormClosed += self.cover_closed
                win.place(self)
            elif not any(s.WorkingArea.IntersectsWith(win.Bounds) for s in Screen.AllScreens):
                win.place(self)
            win.Text = 'Обкладинка серії — ' + self.metadata['title'] + '  ·  ' + self.metadata['custom']['ScanUA.Source']
            win.picture.AccessibleName = win.Text
            site = _relative(self.metadata['url'])[0]
            valid = _is_cover_url(url, site)
            win.display(None, 'Завантажую обкладинку…' if valid else 'На сторінці серії немає доступної обкладинки.')
            focused = self.ContainsFocus or Form.ActiveForm == self
            win.Show(self)
            if focused:
                self.Activate()
            if valid:
                job = self.cover_job = CoverJob(url, self.cover_ready, self.metadata.get('cover_alt', ''))
                job.worker.RunWorkerAsync()
        except Exception as error:
            _log('cover_open_error', error)
            self.clear_cover()
            self.note.Text = 'Не вдалося відкрити обкладинку. Відомості можна застосувати.'

    def cover_ready(self, job, img):
        win = self.cover_window
        if (self.cover_job is not job or self.pending_close or self.IsDisposed or self.Disposing
                or not self.show_cover.Checked or win is None or win.IsDisposed or win.Disposing):
            if img is not None:
                img.Dispose()
            return
        self.cover_job = None
        win.display(img, '' if img is not None else
                    'Не вдалося завантажити обкладинку.\r\n\r\nВимкніть і знову ввімкніть її показ, щоб повторити спробу.')

    def on_overwrite(self, sender, event):
        for index, row in enumerate(self.rows):
            self.grid.Rows[index].Cells[0].Value = bool(
                row['old'] != row['new'] and (self.overwrite.Checked or empty(row['old'], row['key'])))

    def on_full_text(self, sender, event):
        if event.RowIndex < 0 or event.RowIndex >= len(self.rows) or event.ColumnIndex < 2:
            return
        row = self.rows[event.RowIndex]
        value = row['old'] if event.ColumnIndex == 2 else row['new']
        if self.detail_window is not None and not self.detail_window.IsDisposed:
            self.detail_window.Close()
        self.detail_window = FullTextDialog(row['label'], value)
        self.detail_window.Show(self)

    def on_save(self, sender, event):
        if not self.metadata or self.worker.IsBusy or self.saving:
            return
        self.grid.EndEdit()
        for index, row in enumerate(self.rows):
            row['selected'] = bool(self.grid.Rows[index].Cells[0].Value)
        if not any(row['selected'] and row['old'] != row['new'] for row in self.rows):
            self.status.Text = 'Не вибрано жодного зміненого поля.'
            return
        self.saving = True
        self.save.Enabled = self.skip.Enabled = False
        try:
            if _book_key(self.book) != self.target or (self.was_in_library and not self.book.IsInContainer):
                raise ScanError('Запис переміщено або видалено. Закрийте ScanUA і ще раз виберіть потрібний комікс.')
            self.backup = apply_changes(self.book, self.rows, self.backup_dir, self.metadata['url'])
        except Exception as error:
            self.save.Enabled = True
            show_error(self, error)
            return
        finally:
            self.saving = False
            self.skip.Enabled = True
        _log('applied')
        if self.metadata['url'].startswith((ROOTS[1]+PREFIX[1],ROOTS[2]+PREFIX[2])):
            try:
                _remember_title(self.metadata)
            except Exception as error:
                # The record has already been committed. Failure of this
                # optional index must not be reported as a failed book edit.
                _log('local_titles_write_error',error)
        if self.queue:
            self.next_book()
        else:
            self.reset_matches()
            self.show_blank('Дані збережено. Можна вибрати наступний комікс.')
            self.last_saved = True
            self.initial = self.query.Text
            self.status.Text = ('Готово. Відомості оновлено. Щоб перейти до іншого коміксу, '
                                'натисніть «Вибрати файл…».')
            self.skip.Enabled = False

    def on_skip(self, sender, event):
        if self.worker.IsBusy or self.saving:
            return
        if self.queue:
            self.next_book()
        else:
            self.Close()

    def on_stop(self, sender, event):
        self.Close()

    def on_closing(self, sender, event):
        if self.saving:
            event.Cancel = True
            return
        self.pending_close = True
        self.client.stopped = True
        self.clear_cover()

    def on_closed(self, sender, event):
        global _window
        if _window is self:
            _window = None
        if not self.worker.IsBusy:
            self.worker.Dispose()
        _log('closed ' + text(event.CloseReason))


_window = None


def _position(form, parent):
    # Re-evaluate the monitor each time, including after a display is disconnected.
    try:
        if parent is not None and parent.Visible and parent.WindowState != FormWindowState.Minimized:
            area = Screen.FromControl(parent).WorkingArea
        else:
            area = Screen.FromPoint(Cursor.Position).WorkingArea
        form.StartPosition = FormStartPosition.Manual
        if form.WindowState != FormWindowState.Normal:
            form.WindowState = FormWindowState.Normal
        width, height = max(1, area.Width - 12), max(1, area.Height - 12)
        form.MinimumSize = Size(min(form.MinimumSize.Width, width), min(form.MinimumSize.Height, height))
        side = _side_space(area, form.MinimumSize.Width) if form.show_cover.Checked else 0
        if side:
            width = area.Width - side - 24
        form.Size = Size(min(form.Width, width), min(form.Height, height))
        group = form.Width + (side+8 if side else 0)
        form.Location = Point(area.Left + (area.Width - group) // 2,
                              area.Top + (area.Height - form.Height) // 2)
    except Exception as error:
        _log('monitor_fallback', error)
        form.StartPosition = FormStartPosition.CenterScreen


def _notice(message):
    notice = FullTextDialog('ScanUA ' + VERSION, message)
    notice.Size = Size(560, 235)
    notice.MinimumSize = Size(400, 185)
    notice.StartPosition = FormStartPosition.CenterScreen
    notice.Show()
    notice.Activate()


def _open_scanua(books, owner):
    global _window
    _log('ui')
    if owner is not None and (owner.IsDisposed or owner.Disposing):
        _log('owner_closed')
        return
    parent = owner if isinstance(owner, Form) else None
    current = _window
    if current is not None and not current.IsDisposed and not current.Disposing:
        _log('reuse')
        if books:
            current.receive(books)
        if not current.Visible or not any(m.WorkingArea.IntersectsWith(current.Bounds) for m in Screen.AllScreens):
            _position(current, parent)
            if current.cover_window is not None and not current.cover_window.IsDisposed:
                current.cover_window.place(current)
        if not current.Visible:
            current.Show()
        current.foreground()
        return
    if not books:
        _log('empty_selection')
        _notice('Спочатку виберіть один або кілька коміксів у «Теках» чи «Бібліотеці».')
        return
    _log('building')
    dialog = ScrapeDialog(books, Path.Combine(_data_dir(), 'backups'))
    _window = dialog
    try:
        _position(dialog, parent)
        _log('show')
        # Show() is modeless. The host stays enabled even if the window loses focus.
        if parent is not None and parent.Visible:
            dialog.Show(parent)
        else:
            dialog.Show()
        _position(dialog, parent)
        dialog.foreground()
        _log('visible=' + text(dialog.Visible))
    except Exception:
        _window = None
        dialog.clear_cover()
        dialog.Dispose()
        raise


def _failed(error):
    _log('launch_error', error)
    detail = text(getattr(error, 'Message', None) or error)
    _notice('Не вдалося відкрити ScanUA.\r\n' + type(error).__name__ + ' — ' + detail +
            '\r\n\r\nЖурнал запуску — %LOCALAPPDATA%\\ScanUA\\launch.log')


_automation = None
_DIRECT_ID = 'ScanUA_Direct'


def _browsers(parent, visible_only=True):
    # Look only inside the visible view. Inactive tabs may retain selections.
    for child in parent.Controls:
        if child.IsDisposed or (visible_only and not child.Visible):
            continue
        if type(child).__name__ == 'ComicBrowserControl':
            yield child
        elif child.HasChildren:
            for browser in _browsers(child, visible_only):
                yield browser


def _pick_books(owner):
    # Obtain the actual ComicRack records. Never create an unrelated book
    # or silently fall back to the entire library.
    dialog = OpenFileDialog()
    try:
        dialog.Title = 'ScanUA — вибір коміксів'
        dialog.Filter = ('Комікси та PDF|*.pdf;*.cbz;*.cbr;*.cb7;*.cbt;*.zip;*.rar;*.7z;*.tar;*.epub'
                         '|Усі файли|*.*')
        dialog.Multiselect = True
        dialog.CheckFileExists = True
        dialog.RestoreDirectory = True
        if dialog.ShowDialog(owner) != DialogResult.OK:
            _log('picker_cancel')
            return []
        files = list(dialog.FileNames)
    finally:
        dialog.Dispose()
    _log('picker_files=' + text(len(files)))
    app = getattr(globals().get('ComicRack'), 'App', None)
    if app is None or not hasattr(app, 'GetBook'):
        raise ScanError('Ця збірка ComicRack не надає доступу до файлу через GetBook. '
                          'Виділіть комікс у списку й натисніть зелену кнопку S.')
    result = []
    for path in files:
        book = app.GetBook(path)
        if book is None:
            raise ScanError('ComicRack не вдалося відкрити файл «' + _basename(path) +
                              '». Перевірте, чи відкривається він у програмі.')
        result.append(book)
    return _different(result)


def _menu_log(owner):
    path = Path.Combine(_data_dir(), 'launch.log')
    if not File.Exists(path):
        raise ScanError('Журнал поки недоступний. Перевірте доступ до %LOCALAPPDATA%\\ScanUA.')
    records = list(File.ReadAllLines(path))
    detail = FullTextDialog('ScanUA ' + VERSION + ' — журнал запуску',
                            '\n'.join(records[-40:]))
    detail.Show(owner)
    detail.Activate()


class _AutomationLink(object):
    """One fallback for our own menu item, without replacing any ComicRack handlers."""
    def __init__(self, owner):
        self.owner = owner
        self.items = set()
        self.shortcuts = set()
        self.direct_enabled = _options()['direct']
        self.pending = None
        self.timer = Timer()
        self.timer.Interval = 280
        self.timer.Tick += self.check
        owner.FormClosed += self.shutdown

    def set_direct(self, enabled):
        self.direct_enabled = enabled
        for direct in list(self.shortcuts):
            if not direct.IsDisposed:
                direct.Available = enabled
        self.bind()

    def bind(self, sender=None, event=None):
        try:
            if self.owner.IsDisposed or self.owner.Disposing:
                return
            for browser in _browsers(self.owner, False):
                try:
                    self.connect(browser)
                except Exception as error:
                    _log('automation_hook_error', error)
        except Exception as error:
            _log('browser_probe_error', error)

    def connect(self, browser):
        context = browser.ItemView.ItemContextMenuStrip
        if (context is None or context.IsDisposed or context.Visible or
                not context.Items.ContainsKey('miAutomation')):
            return
        menu = context.Items['miAutomation']
        match = 'ScanUA: завантажити відомості (' + VERSION + ')'
        for item in menu.DropDownItems:
            if (isinstance(item, ToolStripMenuItem) and item not in self.items and
                    text(item.Text).replace('&', '') == match):
                # Touch only our own item, once and while the popup is closed.
                # Do not turn off tooltips for other scripts or for the S button.
                item.AutoToolTip = False
                item.ToolTipText = ''
                item.Text = 'Знайти в ScanUA…'
                self.watch(browser, menu, item)
                self.direct_entry(browser, context, menu, item, match)
                break

    def direct_entry(self, browser, context, menu, item, match):
        # Keep the original script command and any assigned shortcut in place.
        # Do not change the position of items while the pointer is over a menu.
        if context.Items.ContainsKey(_DIRECT_ID):
            return
        direct = ToolStripMenuItem()
        direct.Name, direct.Text = _DIRECT_ID, 'ScanUA…'
        direct.AutoToolTip = False
        direct.ToolTipText = ''
        direct.Image = item.Image

        def clicked(sender, event):
            if not self.direct_enabled or self.owner.IsDisposed or browser.IsDisposed or not item.Enabled:
                return
            try:
                # Use exactly this list's working S command, including the
                # normal ComicRack selection and undo handling.
                for strip in browser.Controls:
                    if not isinstance(strip, ToolStrip) or strip.IsDisposed:
                        continue
                    for command in strip.Items:
                        if (isinstance(command, ToolStripButton) and command.Enabled
                                and command.Available and not command.IsDisposed
                                and text(command.Text).replace('&', '') == match):
                            _log('context_button')
                            command.PerformClick()
                            return
                # A custom layout may have no toolbar. Use only this list.
                from cYo.Projects.ComicRack.Engine import ComicBookFilterType
                selected = _different(browser.GetBookList(ComicBookFilterType.Selected))
                _log('context_direct count=' + text(len(selected)))
                if not selected:
                    _notice('Спочатку виділіть комікс у списку.')
                    return
                def launch():
                    try:
                        _open_scanua(selected, self.owner)
                    except Exception as error:
                        _failed(error)
                self.owner.BeginInvoke(MethodInvoker(launch))
            except Exception as error:
                _failed(error)

        def disposed(sender, event):
            self.shortcuts.discard(sender)
        direct.Disposed += disposed
        direct.Available = self.direct_enabled
        self.shortcuts.add(direct)
        direct.Click += clicked
        context.Items.Insert(context.Items.IndexOf(menu), direct)
        _log('context_ready')

    def watch(self, browser, menu, item):
        self.items.add(item)
        def signal():
            if self.pending is not None or not item.Enabled or self.owner.IsDisposed:
                return
            try:
                from cYo.Projects.ComicRack.Engine import ComicBookFilterType
                selected = _different(browser.GetBookList(ComicBookFilterType.Selected))
                if not selected:
                    _log('automation_no_selection')
                    return
                _log('automation_request count=' + text(len(selected)))
                self.pending = selected
                self.timer.Start()
            except Exception as error:
                _log('automation_request_error', error)
        def picked(sender, event):
            if event.ClickedItem == item:
                signal()
        def clicked(sender, event):
            signal()
        def disposed(sender, event):
            self.items.discard(item)
        menu.DropDownItemClicked += picked
        item.Click += clicked
        item.Disposed += disposed
        _log('automation_linked')

    def cancel(self):
        self.timer.Stop()
        self.pending = None

    def check(self, sender, event):
        books = self.pending
        self.cancel()
        if not books or self.owner.IsDisposed or self.owner.Disposing:
            return
        try:
            _log('automation_fallback')
            _open_scanua(books, self.owner)
        except Exception as error:
            _failed(error)

    def shutdown(self, sender, event):
        self.cancel()
        self.timer.Dispose()
        self.items.clear()
        self.shortcuts.clear()


def _route_key(owner):
    return 'BogDIC.ScanUA.Startup.' + text(owner.GetHashCode())


def _install_link(owner):
    # Startup and Books can run in separate IronPython scopes. Keep the
    # shared .NET delegate scoped to the host form, independent of its menus.
    global _automation
    domain = AppDomain.CurrentDomain
    key = _route_key(owner)
    route = domain.GetData(key)
    if route is not None:
        return route
    link = _AutomationLink(owner)
    _automation = link
    def receive(items):
        link.cancel()
        _open_scanua(_different(items), owner)
    route = Action[Object](receive)
    def detach(sender, event):
        global _automation
        if domain.GetData(key) == route:
            domain.SetData(key, None)
        if _automation is link:
            _automation = None
    owner.FormClosed += detach
    domain.SetData(key, route)
    link.bind()
    owner.Activated += link.bind
    for view in owner.Controls.Find('mainView', True):
        view.ControlAdded += link.bind
    _log('link_ready')
    return route


#@Name ScanUA: контекстне меню (0.2.1)
#@Hook Startup
#@Key ScanUAMenu
#@Description Підключити ScanUA до контекстного меню коміксів у бібліотеці й теках.
def ScanUAMenuStart():
    _log('startup')
    main = getattr(globals().get('ComicRack'), 'MainWindow', None)
    if not isinstance(main, Form) or main.IsDisposed:
        _log('missing_main_form')
        return
    def install():
        try:
            _install_link(main)
        except Exception as error:
            _log('menu_setup_error', error)
    try:
        if main.InvokeRequired:
            main.BeginInvoke(MethodInvoker(install))
        else:
            install()
    except Exception as error:
        _log('startup_error', error)


#@Name ScanUA: завантажити відомості (0.2.1)
#@Hook Books
#@Key ScanUA
#@Image ScanUA.png
#@Description Знайти відомості про вибрані комікси на ComixTopia, Зенко або FAUST.
def ScanUA(books):
    _log('command')
    try:
        # Capture the selection before the menu closes. Only touch ComicBook fields on the UI thread.
        selection = list(books) if books is not None else []
        main = getattr(globals().get('ComicRack'), 'MainWindow', None)
        owner = main if isinstance(main, Control) else None

        def run():
            try:
                if isinstance(owner, Form) and not owner.IsDisposed and not owner.Disposing:
                    route = _install_link(owner)
                    route.Invoke(Array[Object](selection))
                else:
                    _open_scanua(_different(selection), owner)
            except Exception as error:
                _failed(error)

        if owner is not None and owner.IsHandleCreated and not owner.IsDisposed:
            try:
                _log('post count=' + text(len(selection)))
                owner.BeginInvoke(MethodInvoker(run))
                return
            except Exception as error:
                _log('post_error', error)
                if owner.InvokeRequired:
                    raise
        run()
    except Exception as error:
        _failed(error)
