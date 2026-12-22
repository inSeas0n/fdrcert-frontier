import FDRCert

/-!
# EmitGoldenVectors — Deterministic Pure-`Init` Lean 4.37.0 Golden Vector Emitter

Serializes all 80 kernel-checked golden vectors in `FDRCert.Checkers.goldenVectors`
directly to `artifacts/golden_vectors.json` (LF, deterministic formatting, zero timestamps)
and computes its exact RFC 6234 SHA-256 digest in Pure-`Init` Lean into
`artifacts/golden_vectors.json.sha256`.
-/

namespace EmitGoldenVectors

open FDRCert
open FDRCert.RatQ
open FDRCert.Checkers

private def jsonStr (s : String) : String :=
  "\"" ++ s ++ "\""

private def jsonRat (q : RatQ) : String :=
  jsonStr (toCanonicalString q)

private def jsonRatList (qs : List RatQ) : String :=
  "[" ++ String.intercalate ", " (qs.map jsonRat) ++ "]"

private def jsonBool (b : Bool) : String :=
  if b then "true" else "false"

private def jsonBoolList (bs : List Bool) : String :=
  "[" ++ String.intercalate ", " (bs.map jsonBool) ++ "]"

private def serializeInputs : GoldenPayload → String
  | .fd1a c =>
    "{" ++
    "\"c\": " ++ jsonRat c.c ++
    ", \"fw\": " ++ jsonRat c.fw ++
    ", \"f0\": " ++ jsonRat c.f0 ++
    ", \"q0\": " ++ jsonRat c.q0 ++
    ", \"beta\": " ++ jsonRat c.beta ++
    ", \"q\": " ++ jsonRat c.q ++
    "}"
  | .fd1b c =>
    "{" ++
    "\"m\": " ++ toString c.m ++
    ", \"alpha\": " ++ jsonRat c.alpha ++
    ", \"ws\": " ++ jsonRatList c.ws ++
    ", \"ratios\": " ++ jsonRatList c.ratios ++
    ", \"q0\": " ++ jsonRat c.q0 ++
    ", \"qr\": " ++ jsonRat c.qr ++
    ", \"beta\": " ++ jsonRat c.beta ++
    ", \"delta\": " ++ jsonRat c.delta ++
    "}"
  | .fd2a c =>
    "{" ++
    "\"m\": " ++ toString c.m ++
    ", \"t\": " ++ jsonRat c.t ++
    ", \"es\": " ++ jsonRatList c.es ++
    "}"
  | .fd2b c =>
    "{" ++
    "\"m\": " ++ toString c.m ++
    ", \"r\": " ++ toString c.r ++
    ", \"j\": " ++ toString c.j ++
    ", \"b\": " ++ toString c.b ++
    ", \"alpha\": " ++ jsonRat c.alpha ++
    ", \"pr\": " ++ jsonRat c.pr ++
    ", \"pj\": " ++ jsonRat c.pj ++
    ", \"gamma\": " ++ jsonRat c.gamma ++
    ", \"gamma0\": " ++ jsonRat c.gamma0 ++
    "}"
  | .fd3a c =>
    "{" ++
    "\"m\": " ++ toString c.m ++
    ", \"i\": " ++ toString c.i ++
    ", \"r\": " ++ toString c.r ++
    ", \"alpha\": " ++ jsonRat c.alpha ++
    "}"
  | .fd3b c =>
    "{" ++
    "\"alpha\": " ++ jsonRat c.alpha ++
    ", \"ws\": " ++ jsonRatList c.ws ++
    ", \"ds\": " ++ jsonBoolList c.ds ++
    ", \"m\": " ++ toString c.m ++
    ", \"i\": " ++ toString c.i ++
    ", \"level\": " ++ jsonRat c.level ++
    "}"
  | .fd4a c =>
    "{" ++
    "\"alpha\": " ++ jsonRat c.alpha ++
    ", \"b\": " ++ jsonRat c.b ++
    ", \"eps\": " ++ jsonRat c.eps ++
    ", \"iTot\": " ++ jsonRat c.iTot ++
    "}"
  | .fd4b c =>
    "{" ++
    "\"nuPre\": " ++ jsonRatList c.nuPre ++
    ", \"nuSuf\": " ++ jsonRatList c.nuSuf ++
    ", \"fPre\": " ++ jsonRatList c.fPre ++
    ", \"fSuf\": " ++ jsonRatList c.fSuf ++
    ", \"alpha\": " ++ jsonRat c.alpha ++
    "}"
  | .fd5a c =>
    "{" ++
    "\"a\": " ++ jsonRat c.a ++
    ", \"b\": " ++ jsonRat c.b ++
    ", \"eps0\": " ++ jsonRat c.eps0 ++
    ", \"delta\": " ++ jsonRat c.delta ++
    ", \"rU\": " ++ jsonRatList c.rU ++
    ", \"p\": " ++ jsonRatList c.p ++
    ", \"r\": " ++ jsonRatList c.r ++
    ", \"dp\": " ++ jsonRatList c.dp ++
    ", \"dm\": " ++ jsonRatList c.dm ++
    ", \"gp\": " ++ jsonRatList c.gp ++
    ", \"gm\": " ++ jsonRatList c.gm ++
    ", \"es\": " ++ jsonRatList c.es ++
    "}"
  | .fd5b c =>
    "{" ++
    "\"lam\": " ++ jsonRat c.lam ++
    ", \"e1\": " ++ jsonRat c.e1 ++
    ", \"e2\": " ++ jsonRat c.e2 ++
    ", \"m0\": " ++ jsonRat c.m0 ++
    ", \"es\": " ++ jsonRatList c.es ++
    "}"
  | .fd6a c =>
    "{" ++
    "\"ps\": " ++ jsonRatList c.ps ++
    ", \"k\": " ++ toString c.k ++
    "}"
  | .fd6b c =>
    "{" ++
    "\"ps\": " ++ jsonRatList c.ps ++
    ", \"k\": " ++ toString c.k ++
    ", \"tauEtd\": " ++ jsonRat c.tauEtd ++
    ", \"tauMax\": " ++ jsonRat c.tauMax ++
    ", \"expectedRetain\": " ++ jsonBool c.expectedRetain ++
    "}"
  | .fd7a c =>
    "{" ++
    "\"p1\": " ++ jsonRat c.p1 ++
    ", \"p2\": " ++ jsonRat c.p2 ++
    ", \"r\": " ++ jsonRat c.r ++
    ", \"rank\": " ++ toString c.rank ++
    ", \"kSrc\": " ++ toString c.kSrc ++
    ", \"kTgt\": " ++ toString c.kTgt ++
    "}"
  | .fd7b c =>
    "{" ++
    "\"b1\": " ++ jsonRat c.b1 ++
    ", \"b2\": " ++ jsonRat c.b2 ++
    ", \"d1\": " ++ jsonRat c.d1 ++
    ", \"d2\": " ++ jsonRat c.d2 ++
    ", \"bound\": " ++ jsonRat c.bound ++
    "}"
  | .fd8a c =>
    "{" ++
    "\"q\": " ++ jsonRat c.q ++
    ", \"rSel\": " ++ toString c.rSel ++
    ", \"mFam\": " ++ toString c.mFam ++
    "}"
  | .fd8b c =>
    "{" ++
    "\"q\": " ++ jsonRat c.q ++
    ", \"rSel\": " ++ toString c.rSel ++
    ", \"mFam\": " ++ toString c.mFam ++
    ", \"famErrs\": " ++ jsonRatList c.famErrs ++
    "}"

private def serializeVector (v : GoldenVector) : String :=
  "    {" ++
  "\"id\": " ++ jsonStr v.id ++
  ", \"pillar\": " ++ jsonStr v.pillar ++
  ", \"kind\": " ++ jsonStr v.kind ++
  ", \"expected_verdict\": " ++ jsonBool v.expectedVerdict ++
  ", \"lean_verdict\": " ++ jsonBool v.payload.verify ++
  ", \"expected_residual\": " ++ jsonRat v.payload.residual ++
  ", \"inputs\": " ++ serializeInputs v.payload ++
  "}"

def renderGoldenVectorsJson : String :=
  let entries := goldenVectors.map serializeVector
  "{\n" ++
  "  \"schema_version\": \"fdrcert-golden-v1\",\n" ++
  "  \"lean_toolchain\": \"leanprover/lean4:v4.37.0\",\n" ++
  "  \"count\": " ++ toString goldenVectors.length ++ ",\n" ++
  "  \"vectors\": [\n" ++
  String.intercalate ",\n" entries ++ "\n" ++
  "  ]\n" ++
  "}\n"

/-! ### Pure-Init RFC 6234 SHA-256 Implementation -/

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def padSha256 (bytes : ByteArray) : ByteArray := Id.run do
  let bitLen : UInt64 := (bytes.size.toUInt64) * 8
  let mut out := bytes.push 0x80
  while out.size % 64 != 56 do
    out := out.push 0x00
  for i in [0:8] do
    let shift : UInt64 := ((7 - i) * 8).toUInt64
    out := out.push (((bitLen >>> shift) &&& 0xff).toUInt8)
  return out

private def readBE32 (bytes : ByteArray) (off : Nat) : UInt32 :=
  let b0 := (bytes.get! off).toUInt32
  let b1 := (bytes.get! (off + 1)).toUInt32
  let b2 := (bytes.get! (off + 2)).toUInt32
  let b3 := (bytes.get! (off + 3)).toUInt32
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

private def hexNibble (n : UInt32) : Char :=
  match n.toNat with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def wordToHex (w : UInt32) : String := Id.run do
  let mut chars : List Char := []
  for i in [0:8] do
    let shift : UInt32 := ((7 - i) * 4).toUInt32
    chars := chars ++ [hexNibble ((w >>> shift) &&& 0xf)]
  return String.ofList chars

def sha256Hex (bytes : ByteArray) : String := Id.run do
  let padded := padSha256 bytes
  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19
  let numBlocks := padded.size / 64
  for b in [0:numBlocks] do
    let base := b * 64
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [0:16] do
      w := w.set! i (readBE32 padded (base + i * 4))
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2 := w[i - 2]!
      let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
      let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
    let mut a := h0
    let mut bb := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut h := h7
    for i in [0:64] do
      let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := h + s1 + ch + sha256K[i]! + w[i]!
      let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
      let maj := (a &&& bb) ^^^ (a &&& c) ^^^ (bb &&& c)
      let temp2 := s0 + maj
      h := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := bb
      bb := a
      a := temp1 + temp2
    h0 := h0 + a
    h1 := h1 + bb
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + h
  return wordToHex h0 ++ wordToHex h1 ++ wordToHex h2 ++ wordToHex h3 ++
         wordToHex h4 ++ wordToHex h5 ++ wordToHex h6 ++ wordToHex h7

end EmitGoldenVectors

def main : IO Unit := do
  let json := EmitGoldenVectors.renderGoldenVectorsJson
  let bytes := json.toUTF8
  let digest := EmitGoldenVectors.sha256Hex bytes
  let atRoot ← System.FilePath.pathExists "formalization.yaml"
  let outDir : System.FilePath := if atRoot then "artifacts" else ".." / "artifacts"
  IO.FS.createDirAll outDir
  IO.FS.writeBinFile (outDir / "golden_vectors.json") bytes
  let shaLine := digest ++ "  golden_vectors.json\n"
  IO.FS.writeBinFile (outDir / "golden_vectors.json.sha256") shaLine.toUTF8
  IO.println s!"Emitted {FDRCert.Checkers.goldenVectors.length} golden vectors (sha256={digest})"
