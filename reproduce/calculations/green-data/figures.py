"""Small vector graphics helpers used for the plots in the manuscript."""
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
import reportlab
from locations import art
for name,file in [('V','Vera.ttf'),('B','VeraBd.ttf')]:
    pdfmetrics.registerFont(TTFont(name,str(Path(reportlab.__file__).parent/'fonts'/file)))
ink, sea, clay, slate = '#192F3A','#00685F','#9A461E','#536874'
light, lilac, grey = '#CBD5D8','#514F88','#ECF1F1'
class Plot:
    def __init__(self,file,w,h,title):
        c = self.c = canvas.Canvas(str(art/file), pagesize=(w,h),invariant=1,pageCompression=1)
        c.setTitle(title)
        c.setAuthor('Brian Mingus')
        c.setLineCap(1)
        c.setLineJoin(1)
        self.w,self.h = w,h
    def label(self,x,y,s,size=8.4,color=ink,align='left',bold=False):
        c=self.c
        c.setFillColor(HexColor(color))
        c.setFont('B' if bold else 'V',size)
        {'left':c.drawString,'mid':c.drawCentredString,'right':c.drawRightString}[align](x,y,str(s))
    def stroke(self,pts,col=ink,w=1,dash=()):
        pts=list(pts)
        c=self.c
        c.setStrokeColor(HexColor(col))
        c.setLineWidth(w)
        c.setDash(list(dash),0)
        p=c.beginPath()
        p.moveTo(*pts[0])
        for xy in pts[1:]:p.lineTo(*xy)
        c.drawPath(p,stroke=1,fill=0)
    def line(self,x,y,u,v,col=ink,w=1,dash=()):
        self.stroke([(x,y),(u,v)],col,w,dash)
    def dot(self,x,y,col=ink,r=2):
        self.c.setFillColor(HexColor(col))
        self.c.circle(x,y,r,stroke=0,fill=1)
    def box(self,x,y,w,h,col=grey):
        self.c.setFillColor(HexColor(col))
        self.c.rect(x,y,w,h,stroke=0,fill=1)
    def end(self):
        self.c.showPage()
        self.c.save()

