#!/usr/bin/env python3
"""Run in the note directory with pdflatex, reportlab and pypdf installed."""
from pathlib import Path
import io
import subprocess
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from pypdf import PdfReader, PdfWriter

titles = ["Growth and diameter", "Initialization", "Volume and tuple level",
          "Short powers", "Prediction", "Conditional covariance", "The entropy sum",
          "Restriction counts", "The final volume bound"]

def add_running_head(page, index):
    width, height = float(page.mediabox.width), float(page.mediabox.height)
    margin = 24 * 72 / 25.4
    b = io.BytesIO()
    c = canvas.Canvas(b, pagesize=(width,height), invariant=True)
    ink, grey, teal = map(HexColor, ["#132B40","#495F71","#006656"])
    c.setFillColor(teal)
    c.setFont("Helvetica-Bold",8.7)
    c.drawString(margin,height-38,"ALTERNATING GROUPS")
    c.setFont("Helvetica",9)
    c.setFillColor(grey)
    c.drawRightString(width-margin,height-38,titles[index])
    c.setStrokeColor(HexColor("#B5CEC9"))
    c.setLineWidth(0.6)
    c.line(margin,height-48,width-margin,height-48)
    c.line(margin,51,width-margin,51)
    c.setFillColor(grey)
    c.setFont("Helvetica",8.3)
    c.drawString(margin,35,"Quantitative supplement   /   Lean 4.36.0")
    c.setFillColor(ink)
    c.setFont("Helvetica-Bold",8.6)
    c.drawRightString(width-margin,35,f"{index+1}   /   {len(titles)}")
    c.showPage()
    c.save()
    b.seek(0)
    page.merge_page(PdfReader(b).pages[0])

def main():
    for _ in range(2):
        with Path("tex-build.log").open("wb") as log:
            subprocess.run(["pdflatex","-no-shell-escape","-halt-on-error",
                            "-interaction=nonstopmode","-jobname=body","explicit-exponent.tex"],
                            check=True,stdout=log,stderr=subprocess.STDOUT)
    diagnostics = Path("tex-build.log").read_text(errors="replace")
    for marker in ["Overfull", "Missing character"]:
        if marker in diagnostics:
            raise ValueError(f"{marker} in tex-build.log")
    source = PdfReader("body.pdf")
    assert len(source.pages) == len(titles)
    doc = PdfWriter()
    doc.add_metadata({"/Title":"An explicit exponent for alternating groups",
                      "/Subject":"Quantitative estimates for the undirected Cayley diameter of Alt(n)",
                      "/Author":"Quantitative proof supplement"})
    for i,p in enumerate(source.pages):
        add_running_head(p,i)
        doc.add_page(p)
        doc.add_outline_item(titles[i], i)
    name="explicit-exponent.pdf"
    with open(name,"wb") as out:
        doc.write(out)
    pdf=PdfReader(name)
    assert len(pdf.pages)==len(titles)
    for i,p in enumerate(pdf.pages):
        value=p.extract_text()
        assert len(value)>1100 and titles[i] in value
    print("Checked",len(pdf.pages),"pages in",name)

if __name__=="__main__":
    main()
