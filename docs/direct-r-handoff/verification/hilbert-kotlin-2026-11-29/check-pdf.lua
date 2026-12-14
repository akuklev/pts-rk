local doc = assert(pdfe.open(arg[1]))
local catalog, pages = pdfe.getcatalog(doc), pdfe.pagestotable(doc)
local function decode(text)
  local raw = text:gsub("\\([0-7][0-7][0-7])", function(x) return string.char(tonumber(x, 8)) end)
  if raw:sub(1,2) ~= "\254\255" then return raw end
  local chars = {}
  for i = 3, #raw, 2 do chars[#chars+1] = utf8.char(raw:byte(i)*256 + raw:byte(i+1)) end
  return table.concat(chars)
end
local info = pdfe.getinfo(doc)
local nat = arg[2] == "nat"
local pointfree = arg[2] == "pointfree"
local rewrite, streaming = arg[2] == "rewrite", nat or arg[2] == "streaming"
local title = streaming and "Streaming normalization" or rewrite and "Rewrite-only normalization" or "Normalization"
local expectedTitle = pointfree and "Typechecker for pointfree PTSrk" or title .. " and typechecking for Hilbert PTS-rk in Kotlin"
assert(decode(info.Title) == expectedTitle)
assert(decode(info.Author) == table.concat({
  "Alexander Kuklev · https://orcid.org/0009-0004-1019-4205 · a@kuklev.com · Radboud Univ. Nijmegen, Department of Software Science",
  "Pavel Sokolov · https://orcid.org/0009-0001-6922-2870 · ppsokolov@hse.ru · HSE University, Laboratory of Theoretical Computer Science",
  "GPT6 · OpenAI"}, "\n"))
local intro = catalog.Outlines.First
assert(decode(intro.Title) == "Introduction" and intro.A.D == "section.1")
local mark = intro.First
for n,s in ipairs({"Combinatory logic and its purpose","Typed lambda calculi and illative combinatory logic","What the typechecker must know"}) do
  assert(decode(mark.Title)==s and mark.A.D=="subsection.1."..n and tostring(mark.Parent)==tostring(intro))
  mark=mark.Next
end
local cited, destinations, sources, contact = {}, {}, {}, {}
local function visit(node)
  if node.Kids then for i=1,#node.Kids do visit(node.Kids[i]) end end
  if node.Names then for i=1,#node.Names,2 do destinations[node.Names[i]]=node.Names[i+1].D end end
end
visit(catalog.Names.Dests)
for n=1,#pages do
  local anns=pdfe.getpage(doc,n).Annots
  for i=1,anns and #anns or 0 do
    local a=anns[i].A
    if a and a.URI then
      local uri=a.URI:gsub("\\([()\\])", "%1")
      if n==1 then contact[uri]=true end
      if n==#pages then sources[uri]=true end
    elseif a and a.S=="GoTo" and a.D:match("^cite%.") then
      local _, _, object = pdfe.getfromarray(assert(destinations[a.D]),1)
      assert(object==pages[#pages][3] and n<#pages)
      cited[a.D:match("@(.+)$")]=true
    end
  end
end
for _,uri in ipairs({"https://orcid.org/0009-0004-1019-4205","https://orcid.org/0009-0001-6922-2870","mailto:a@kuklev.com","mailto:ppsokolov@hse.ru"}) do assert(contact[uri], uri) end
local expected = {
  schonfinkel="https://doi.org/10.1007/BF01448013",
  illative="https://doi.org/10.2307/2275096",
  hilbert="https://doi.org/10.2168/LMCS-4(1:1)2008",
  ranks="https://arxiv.org/abs/2610.25085",
  catalogue="https://github.com/akuklev/pts-rk/blob/2990dd5527a4f6fad99f72a3fceb97a96f1209bd/theories/CombinatoryLogic-rk/CatalogueHilbert.v",
  builders="https://kotlinlang.org/docs/type-safe-builders.html",
  integers="https://docs.oracle.com/en/java/javase/21/docs/api/java.base/java/math/BigInteger.html",
  hoas="https://www.cs.cmu.edu/~fp/papers/pldi88.pdf",
  nbe="https://www.math.lmu.de/~schwicht/papers/lics91/paper.pdf",
}
if rewrite or streaming then
  expected.hoas, expected.nbe = nil, nil
  expected.cbor = "https://www.rfc-editor.org/rfc/rfc8949.html"
  expected["kotlin-cbor"] = "https://kotlinlang.org/docs/serialization-cbor.html"
end
if streaming then
  expected.cborseq = "https://www.rfc-editor.org/rfc/rfc8742.html"
  expected.cborreader = "https://peteroupc.github.io/CBOR/api/com.upokecenter.cbor.CBORObject.html"
end
if nat then
  expected.integers, expected["kotlin-cbor"] = nil, nil
  expected["kotlin-value"] = "https://kotlinlang.org/docs/inline-classes.html"
  expected["kotlin-numbers"] = "https://kotlinlang.org/docs/numbers.html"
end
if arg[2] == "kernel" then
  assert(decode(info.Subject) == "Combinator rewrites, dependent types and the 66-scheme Hilbert catalogue")
  expected.integers, expected.hoas, expected.nbe = nil, nil, nil
  expected["kotlin-value"] = "https://kotlinlang.org/docs/inline-classes.html"
  expected["kotlin-numbers"] = "https://kotlinlang.org/docs/numbers.html"
  expected["kotlin-test"] = "https://kotlinlang.org/api/core/kotlin-test/"
end
if arg[2] == "literate" or pointfree then
  local catalogue = pointfree and "pointfree" or "Hilbert"
  assert(decode(info.Subject) == "Combinator rewrites, dependent types and the 66-scheme " .. catalogue .. " catalogue")
  expected.integers, expected.hoas, expected.nbe = nil, nil, nil
  expected.literate = "https://github.com/akuklev/Literate_Kotlin/tree/9951116ab700f70cdbaad6dbb919d875b7fc5dae"
  expected["kotlin-native"] = "https://kotlinlang.org/docs/native-overview.html"
  expected["kotlin-wasm"] = "https://kotlinlang.org/docs/wasm-overview.html"
  expected["kotlin-test"] = "https://kotlinlang.org/api/core/kotlin-test/"
end
if pointfree then
  expected["bunder-dekkers"], expected.hilbert = expected.hilbert, nil
  expected.catalogue = "https://github.com/akuklev/pts-rk/blob/2990dd5527a4f6fad99f72a3fceb97a96f1209bd/theories/CombinatoryLogic-rk/README.md#L1408-L1425"
  if cited.curry then expected.curry = "https://doi.org/10.2307/2269292" end
end
local count = 0
for key,uri in pairs(expected) do
  assert(cited[key], key .. " citation")
  assert(sources[uri], uri)
  count = count + 1
end
print(#pages.." pages, three author records, all headings, "..count.." linked citations and source URLs")
