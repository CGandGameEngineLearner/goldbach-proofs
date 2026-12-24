import Mathlib
import Conjectures.TriangleLogSaving.Jd05

/- SPDX-License-Identifier: Apache-2.0
The approved JD05 proof supplies the frame, its clique geometry and
the five-dimensional determinant lemma. We extend the high-bit test
of JD05.Lanes and the bundled checks of JD05.Wind to an adaptive fifth
coordinate. This tests the first 175 rows with a singleton, independently
of the original sixth-point completion. The second coordinate option
is a coordinate evaluation forced to vanish by a nested pair.
-/
namespace OnePoint
open Finset Extra
open JRSeven (D)

def word (q : Bool) : ℕ :=
  if q then 177693592050674673877485628753676132286526904335207693613505873434359301351480583557541745761313839839858334540134898042261174363179568245299108787628566212758491553375657168784486856794600135845894536179163844767197948926928086588181568529502848160571116374896872806128514330248568583568866657390839013990651574833690722924758779325485092619292442495469580131775600837013848786234808212038127326181170974395872664247773945576113820849917291774800153320282943552849943174196746050353181339098192976225368392810063617076416769112224653267768872162308690636488907991682137383465503142148889087879688232119636158808540190137513904914805667514019715101990346532337485115355670530888255216653552056832445968770184164269706002924823097307681913789111736639948898913515736020714828161975174413925863882411418327886258997054939511344259271815131554509449501640286767389361418001507591343687230383897628967635927552725816397682787269729270518521828735832882679284761164381646059707014521727755305371495289426298660812056131395952131324172775143571091449251469509395380361307391791647140727913215464168231764066260833117408634718494458065742417572398316225824329762866996956426329781957456140142952363891029732944689816605981387839126839558092807027272336104971377755622019661798627
  else 177693592050674673877485628753676132286654424871792111176908459147799054958556246271078907458777613294896990969840883992376056977406662741490723748162508213780599742022926592505696631581769229534977010134365237843027403598110557119717917009988050857665436185884776243822092885180522548734874988005172419972501908154552419738970747230547381493036766847071657952427128608108615068042452271103289259384635034537469454801220264104433243661454809011066088684015351525270409193948595836285733666850936306948762738711296533764078341022612085805970834061598093590501906610659974263305742569711281949192661302744757796088676595736565214401979239192810879060278140257778554390592341422789202558164985473550816082248291462499185585144730663389910133227163521591409980919808813627866665945593230596946676679938040926333338742825224324650545970980877103564836248772807826952303306119556891495324173170800811264729737644423820933017228876635335709197455268233828859597975042001956782478338261193358614409056465040971190341731939513049212148395636222879214679013403884973166790456692953871923730074669226553097831120772995762511145259864984424002314204615812185076674875679310190165524661902155293230520486291469511133993538552576105305536540717557753725659879637427966333148437275475970

def coeff (q : Bool) (i : ℕ) : ℤ := (((word q >>> (24*i)) % 2^24 : ℕ) : ℤ) - 2^23

def column5 (q : Bool) (i : ℕ) : GVec :=
  ![vec i 0,vec i 1,vec i 2,vec i 3,coeff q i]

def packedFor (q : Bool) : GVec := fun p =>
  (List.range 176).foldr (fun i z => column5 q i p + 2^160*z) 0

/- Split before packing. Each of the two full tables can be shared across
all triples, even when the flag expression depends on many row indices. -/
def pack5 (q : Bool) : GVec := if q then packedFor true else packedFor false

def above (q : Bool) (r : ℕ) : GVec := fun p => (pack5 q p + high r) / (2*high r)
def residue (q : Bool) (r : ℕ) : GVec := fun p =>
  pack5 q p - 2*high r * above q r p - width r * column5 q r p

set_option maxRecDepth 16384 in
set_option maxHeartbeats 32000000 in
lemma bounds : ∀ q : Bool, ∀ r : Fin 175, ∀ p : Fin 5,
    |residue q r p| * 2^125 ≤ width r := by decide +kernel

lemma error {a : GVec} (h : Extra.small a) (q : Bool) {r : ℕ} (hr : r < 175) :
    |2 * bil a (residue q r)| ≤ width r := by
  have t (p) : 16 * |a p * residue q r p| ≤ width r := by
    rw [abs_mul]
    have v := mul_le_mul_of_nonneg_right (h p) (abs_nonneg (residue q r p))
    have u : |residue q r p| * 2^125 ≤ width r := bounds q ⟨r,hr⟩ p
    linarith only [v,u,abs_nonneg (residue q r p)]
  have w (p) := (abs_le.mp (le_refl |a p * residue q r p|))
  unfold bil
  rw [abs_le]
  constructor <;> linarith only [t 0,t 1,t 2,t 3,t 4,w 0,w 1,w 2,w 3,w 4,
    show 0 ≤ width r by unfold width; positivity]

def testBitPair (q : Bool) (a : GVec) :=
  (bias + 2*bil a (pack5 q)).toNat &&& (bias - 2*bil a (pack5 q)).toNat &&& heads

set_option maxHeartbeats 2400000 in
lemma bit_pair {q : Bool} {a : GVec} (h : Extra.small a)
    (hp : 0 ≤ bias + 2*bil a (pack5 q)) (hn : 0 ≤ bias - 2*bil a (pack5 q))
    {r : ℕ} (hr : r < 175) (z : bil a (column5 q r) = 0) :
    (testBitPair q a).testBit (pos r) = true := by
  have d : digitOK r := digit_valid ⟨r,by omega⟩
  have eq : bil a (pack5 q) = bil a (residue q r) + 2*high r * bil a (above q r) := by
    calc
      _ = bil a (residue q r) + 2*high r * bil a (above q r) +
          width r * bil a (column5 q r) := by unfold bil residue; ring
      _ = _ := by rw [z,mul_zero,add_zero]
  have lift (s : ℤ) (sign : s = 1 ∨ s = -1)
      (lo : 0 ≤ bias + s * (2*bil a (pack5 q))) :
      (bias + s * (2*bil a (pack5 q))).toNat.testBit (pos r) = true := by
    have step : high r = 2^pos r := rfl
    have bd : 3 * width r < high r := by
      rw [high_eq]
      exact mul_lt_mul_of_pos_right (by decide) (by unfold width;positivity)
    have cap := abs_le.mp (error h q hr)
    apply upper_bit (y:=bias % (2*high r) + s * (2*bil a (residue q r)))
      (h:=bias / (2*high r) + s * (2*bil a (above q r))) lo
    · rw [← step,eq]
      linear_combination -(Int.emod_add_mul_ediv bias (2*high r))
    · rw [← step]
      rcases sign with rfl|rfl <;> linarith only [d.2.1,cap]
    rw [← step]
    rcases sign with rfl|rfl <;> linarith only [d.2.2.1,cap,bd]
  have p := lift 1 (.inl rfl) (by rwa [one_mul])
  have n := lift (-1) (.inr rfl) (by rwa [neg_one_mul,← sub_eq_add_neg])
  rw [one_mul] at p
  rw [neg_one_mul,← sub_eq_add_neg] at n
  rw [testBitPair,Nat.testBit_and,Nat.testBit_and,p,n,d.1]
  rfl


def joined5 (q : Bool) (i : ℕ) (u : Bool) :=
  if u then column5 q i + column5 q (label i) else column5 q i

def last5 (q : Bool) (t : ℕ) : GVec :=
  if t = 176 then ![1,11,121,1331,14641] else column5 q t

def adapt (i j k : ℕ) (u v w : Bool) :=
  (i == 102 && u) || (j == 102 && v) || (k == 102 && w)

def safe (q : Bool) (a : GVec) (s : ℕ) : Bool :=
  decide (Extra.small a ∧ 0 ≤ bias + 2*bil a (pack5 q) ∧ 0 ≤ bias - 2*bil a (pack5 q)) &&
    (testBitPair q a ||| s == s)

def triple (i j k : ℕ) :=
  (choices i).all fun u => (choices j).all fun v => (choices k).all fun w =>
    let q := adapt i j k u v w
    (fourths i j k).all fun t =>
      safe q (normal (joined5 q i u) (joined5 q j v) (joined5 q k w) (last5 q t))
        (token i u ||| token j v ||| token k w ||| tagBits t ||| 2^pos 175)

def audit (i : ℕ) : Bool :=
  let g := (List.range 176).filter (later i)
  g.all fun j => g.all fun k => !(later j k) || triple i j k

def run (a n : ℕ) := (List.range n).all fun i => audit (a+i)
def Passed : Prop := ∀ i ∈ I, audit i = true

lemma cover {a n : ℕ} (h : run a n = true) {i : ℕ} (lo : a ≤ i) (hi : i < a+n) :
    audit i = true := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lo
  exact List.all_eq_true.mp h k (List.mem_range.mpr (by omega))

end OnePoint
