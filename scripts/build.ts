import {NodeCompiler} from '@myriaddreamin/typst-ts-node-compiler'
import {writeFileSync,readFileSync} from 'node:fs'
import {createCanvas} from '@napi-rs/canvas'
const c=NodeCompiler.create()
const doc=c.compile({mainFileContent:readFileSync('ShortPeriods.typ','utf8')})
if(doc.hasError()){console.log(c.fetchDiagnostics(doc.takeError()).slice(0,10));process.exit(1)}
const data=c.pdf(doc.result)
writeFileSync('ShortPeriods.pdf',data)
const pdf=await import('pdfjs-dist/legacy/build/pdf.mjs')
const p=await pdf.getDocument({data:new Uint8Array(data)}).promise
for(let i=1;i<=p.numPages;i++){
let page=await p.getPage(i),v=page.getViewport({scale:.8}),canvas=createCanvas(Math.ceil(v.width),Math.ceil(v.height))
await page.render({canvasContext:canvas.getContext('2d'),viewport:v}).promise
writeFileSync('page'+i+'.png',canvas.toBuffer('image/png'))
let str=(await page.getTextContent()).items.map(x=>x.str).join(' ')
console.log(i,str.length,str.slice(50,106),str.slice(-80))
}
