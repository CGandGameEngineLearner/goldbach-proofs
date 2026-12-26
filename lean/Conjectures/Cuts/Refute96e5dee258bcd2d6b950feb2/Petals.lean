import Mathlib
import Conjectures.Cuts.Refute96e5dee258bcd2d6b950feb2.Relation
import Conjectures.Cuts.Refute96e5dee258bcd2d6b950feb2.Space

/- PetalData -/

namespace Reed.Petal
def three : ℕ := 176071057839257748323891506960577436251379996678512025412158357660893489369060060024311452546611455010004530583828705087440928565213193480865140598007841480895670644892725669552912332096713481958435598189326363046887406951971606564768089139042417132764627242258020231748673258211726696451562961935148151288366910052121454890196341334985715274934677709605787654092259808966791536107176187485150608237183727946960410550723358496560040692862081460240008578962798697025836571454411602939792168380177823248455983465603085518156436241910838980016774130187111943403217367529831777185858712823067951538896390154769863872996984147022101242045653985170564291303835175260311152959415467740064830918433729874483605798294545248799048335378344578079077899384556485710383128241775423311129745063629528106445942173413845019084460389188641225373417992276760809962776128769877299504587796801494116221146699265103285226299229231221741596757050218669051450073394644459476096335493068823809996701179362126379306349136117529277228425326422334157065492954573594934130122445628957362206643900609686891546254668329648151118500259421365990966137774950082088749921369622017225079276326862469600446114227962599659401000618107955100154741288989125006364717541563406
def six : ℕ := 47355307944193604360643195352529450908842845943784518915413937895681187436261459848462400037758612345023270449069256370437542538724443865077376709406855277932370878129708646217387109681426965468934000541776094323245807773946648666497315397264100577724730951882186883249558772819918092923685862795267803551259055821844547474839016752654134585033966611746461074855345067292369260097447262682407878496615105262491117820792481549206576685046130907169638892156667151805236979345118433096171957231265772400204356177249329903995891522119035709740096291229407127325802577616153023730966332238386236957425595926970820601763859851393336128749797718429985956363553374968876275012852244781123711956190888085275774309513164233550974951944486414149516840678499917505065036340625691912952405158592727969684846677758575008129796293210044812961516458166575173997243806950382454623479458490413979506016414441097169450657422129837906495899616773417268668042655878644725109777173944936074079143763870214613127712322202513227163603314881028583404861140702149006136553088451354777076273224762323046811082063730647366500719475832938647695590096952487569466341248285511908428060883258461098832878887073565512817039784596477292587186970172983704423828876546340705072361365770826836398283213191174743544590358226408947330503848116103098955807831312528282434063879087973045139742759737945733006804682156541804384717825390111771866831737862030721572472988433999308868052901883862477462510796645232164722713717944578828603729224047682842608967157079473970010410895730703354323418290028877135850927985014046601932915432293948512606358787291785139983025307153750226991661305992642771173448908459750887782952516687662792876516929265529033230547687173360412589770330487996105412967134356673339813855190950170672624033969625467978614737589404168800213109601077789679312760502593775346682944250860136128334227850926742209029408247519321788040709324093635696802071332130570274693359246053031788182812488942968724141071631619787614013249550932680238751860858258782708508722623326847594964910649620961579123532884691184141608515675133707638625702103707497403798592205141880391370873009174872940855670858470733054093249710544860671517123204269009173350613318157303604684072006884415839052107381299329463321114937579782742745638422894687794541151400109981942260972916256862717808125900971783792678121877288310327429798451234721395519478361651069050852364729914311824648648159158362804562064697598136752768028424
def colDigits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, w =>
    let i := w % 256
    if i = 0 then 0 else (1 <<< (i-1)) ||| colDigits n (w >>> 8)

def col (x : ℕ) := colDigits 6 (six >>> (48*x)) % (2^175)

def transposed := (List.range 171).all fun x => (List.range 175).all fun i =>
  (col x).testBit i == (code 2 i).testBit x

def many (n : ℕ) := (n &&& (n-1)) != 0
def trio (x y z : ℕ) := many ((col x ^^^ col y) &&& (col x ^^^ col z))
def quad (x y z w : ℕ) :=
  let p := col x ^^^ col y
  many (p ^^^ (p &&& (col z ^^^ col w)))

def pick (x k : ℕ) := (three >>> (24*x + 8*k)) % 256
def petal (x i : ℕ) := (spots 2 i).filter fun y => y != x
def twoOK (x i j : ℕ) :=
  (petal x i).all fun y => (petal x j).all fun z => trio x y z
def allOK (x i j k : ℕ) :=
  (petal x i).all fun y => (petal x j).all fun z => (petal x k).all fun w =>
    quad x y z w && quad x z y w && quad x w y z
def OK (x i j k : ℕ) := decide (
  i < 175 ∧ j < 175 ∧ k < 175 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
  (code 2 i &&& code 2 j) = 2^x ∧ (code 2 i &&& code 2 k) = 2^x ∧
  (code 2 j &&& code 2 k) = 2^x ∧
  twoOK x i j ∧ twoOK x i k ∧ twoOK x j k ∧ allOK x i j k)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem transpose_ok : transposed = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem cover_ok : (List.range 171).all
    (fun x => OK x (pick x 0) (pick x 1) (pick x 2)) = true := by decide +kernel

end Reed.Petal

/- PetalBits -/

namespace Reed.Petal
open Finset
open scoped Classical

def enough (P : Finset ℕ → Prop) := 2 ≤ ((I.image (row 2)).filter P).card
def Three (x y z : ℕ) := enough fun U => sep U x y ∧ sep U x z
def Four (x y z w : ℕ) := enough fun U => sep U x y ∧ ¬ sep U z w

variable {P : Finset ℕ → Prop} {i j x y z w : ℕ}

theorem enough2 (hi : i ∈ I) (hj : j ∈ I) (d : i ≠ j)
    (p : P (row 2 i)) (q : P (row 2 j)) : enough P :=
  one_lt_card.mpr ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ hi,p⟩,
    _,mem_filter.mpr ⟨mem_image_of_mem _ hj,q⟩,data_diff 2 (by decide) i hi j hj d⟩

theorem enough_bits {n : ℕ} (h : many n) (hp : ∀ i, n.testBit i → i ∈ I ∧ P (row 2 i)) :
    enough P := by
  have ne : n ≠ 0 := by
    intro eq
    simp [many,eq] at h
  obtain ⟨i,hi⟩ : ∃ i, n.testBit i = true := by
    by_contra! no
    apply ne
    apply Nat.eq_of_testBit_eq
    intro j
    simpa using no j
  by_contra low
  have eq : n = 2^i := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_two_pow]
    by_cases d : i = j
    · subst j
      simp [hi]
    rw [decide_eq_false d]
    cases hj : n.testBit j with
    | false => rfl
    | true => exact (low (enough2 (hp i hi).1 (hp j hj).1 d (hp i hi).2 (hp j hj).2)).elim
  exact (bne_iff_ne.mp h) ((Nat.and_sub_one_eq_zero_iff_isPowerOfTwo ne).mpr ⟨i,eq⟩)

theorem hit (hx : x ∈ D) (hi : i ∈ I) : (col x).testBit i ↔ x ∈ row 2 i := by
  have e := List.all_eq_true.mp (List.all_eq_true.mp transpose_ok x
    (List.mem_range.mpr (mem_range.mp hx))) i (List.mem_range.mpr (mem_range.mp hi))
  rw [actual 2 (by decide) _ hi,mem_cells,and_iff_right hx,beq_iff_eq.mp e]

theorem active (h : (col x ^^^ col y).testBit i) : i ∈ I := by
  by_contra hi
  have g : ¬ i < 175 := mt mem_range.mpr hi
  simp only [col,Nat.testBit_xor,Nat.testBit_mod_two_pow,decide_eq_false g] at h
  simp at h

theorem diff (hx : x ∈ D) (hy : y ∈ D) (hi : i ∈ I) :
    (col x ^^^ col y).testBit i ↔ sep (row 2 i) x y := by
  rw [Nat.testBit_xor,sep,← hit hx hi,← hit hy hi]
  cases (col x).testBit i <;> cases (col y).testBit i <;> decide

theorem less (p q : ℕ) : (p ^^^ (p &&& q)).testBit i ↔ p.testBit i ∧ ¬ q.testBit i := by
  rw [Nat.testBit_xor,Nat.testBit_and]
  cases p.testBit i <;> cases q.testBit i <;> decide

theorem three_of_bits (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (ok : trio x y z) : Three x y z := by
  apply enough_bits ok
  intro i hi
  rw [Nat.testBit_and,Bool.and_eq_true] at hi
  have h := active hi.1
  exact ⟨h,(diff hx hy h).mp hi.1,(diff hx hz h).mp hi.2⟩

theorem four_of_bits (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D)
    (ok : quad x y z w) : Four x y z w := by
  apply enough_bits ok
  intro i hi
  rw [less] at hi
  have h := active hi.1
  exact ⟨h,(diff hx hy h).mp hi.1,mt (diff hz hw h).mpr hi.2⟩
end Reed.Petal

/- PetalLines -/

namespace Reed.Petal
open Finset

variable {i j k x y z w : ℕ}

theorem base (hx : x ∈ D) : ∃ i j k, OK x i j k :=
  ⟨_,_,_,List.all_eq_true.mp cover_ok x (List.mem_range.mpr (mem_range.mp hx))⟩

theorem crosses (hi : i ∈ I) (hj : j ∈ I) (hx : x ∈ D)
    (e : (code 2 i &&& code 2 j) = 2^x) :
    x ∈ row 2 i ∧ x ∈ row 2 j ∧
    ∀ y, y ≠ x → ¬ (y ∈ row 2 i ∧ y ∈ row 2 j) := by
  have h : (row 2 i ∩ row 2 j : Finset ℕ) = {x} := by
    ext z
    have g := congrArg (fun n : ℕ => n.testBit z) e
    change (code 2 i &&& code 2 j).testBit z = (2^x : ℕ).testBit z at g
    rw [Nat.testBit_and,Nat.testBit_two_pow,Bool.eq_iff_iff,Bool.and_eq_true,
      decide_eq_true_eq] at g
    rw [mem_inter,mem_singleton,actual 2 (by decide) i hi,actual 2 (by decide) j hj,
      mem_cells,mem_cells]
    grind
  have g : x ∈ row 2 i ∩ row 2 j := by rw [h]; simp
  exact ⟨(mem_inter.mp g).1,(mem_inter.mp g).2,fun y ne t =>
    ne (mem_singleton.mp (h ▸ (mem_inter.mpr t : y ∈ row 2 i ∩ row 2 j)))⟩

theorem on_list (hi : i ∈ I) (p : y ∈ row 2 i) (n : y ≠ x) : y ∈ petal x i := by
  have h := (spot_ok 2 (by decide) i hi).2.1
  rw [← h,List.mem_toFinset] at p
  exact List.mem_filter.mpr ⟨p,bne_iff_ne.mpr n⟩

theorem pair_ok (hi : i ∈ I) (hj : j ∈ I) (h : twoOK x i j)
    (p : y ∈ row 2 i) (q : z ∈ row 2 j) (yn : y ≠ x) (zn : z ≠ x) : trio x y z :=
  List.all_eq_true.mp (List.all_eq_true.mp h _ (on_list hi p yn)) _ (on_list hj q zn)

theorem full_ok (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (h : allOK x i j k)
    (p : y ∈ row 2 i) (q : z ∈ row 2 j) (r : w ∈ row 2 k)
    (yn : y ≠ x) (zn : z ≠ x) (wn : w ≠ x) :
    quad x y z w ∧ quad x z y w ∧ quad x w y z := by
  have a := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h _
    (on_list hi p yn)) _ (on_list hj q zn)) _ (on_list hk r wn)
  simpa only [Bool.and_eq_true,and_assoc] using a
end Reed.Petal

/- PetalThree -/

namespace Reed.Petal
open Finset

variable {x y z : ℕ}

theorem three_law (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (yn : y ≠ x) (zn : z ≠ x) : Three x y z := by
  by_contra low
  have fail : ¬ trio x y z := fun h => low (three_of_bits hx hy hz h)
  have alt {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (ij : i ≠ j)
      (e : (code 2 i &&& code 2 j) = 2^x) (ck : twoOK x i j) :
      (y ∈ row 2 i ∨ z ∈ row 2 i) ↔ ¬ (y ∈ row 2 j ∨ z ∈ row 2 j) := by
    obtain ⟨xi,xj,apart⟩ := crosses hi hj hx e
    constructor
    · rintro (p|p) (q|q)
      · exact apart y yn ⟨p,q⟩
      · exact fail (pair_ok hi hj ck p q yn zn)
      · have h := pair_ok hi hj ck p q zn yn
        rw [trio,Nat.and_comm] at h
        exact fail h
      · exact apart z zn ⟨p,q⟩
    · intro q
      by_contra p
      apply low
      apply enough2 hi hj ij
      · exact ⟨iff_of_true xi (not_or.mp p).1,iff_of_true xi (not_or.mp p).2⟩
      · exact ⟨iff_of_true xj (not_or.mp q).1,iff_of_true xj (not_or.mp q).2⟩
  obtain ⟨i,j,k,ok⟩ := base hx
  obtain ⟨hi,hj,hk,ij,ik,jk,a,b,c,u,v,w,_⟩ := of_decide_eq_true ok
  have p := alt (mem_range.mpr hi) (mem_range.mpr hj) ij a u
  have q := alt (mem_range.mpr hi) (mem_range.mpr hk) ik b v
  have r := alt (mem_range.mpr hj) (mem_range.mpr hk) jk c w
  grind only
end Reed.Petal

/- PetalFour -/

namespace Reed.Petal
open Finset

def alone (x y z w : ℕ) :=
  ∃ i ∈ I, x ∈ row 2 i ∧ y ∉ row 2 i ∧ z ∉ row 2 i ∧ w ∉ row 2 i

variable {x y z w : ℕ}

theorem swap_last (h : quad x y w z) : quad x y z w := by
  rw [quad,Nat.xor_comm (col z) (col w)]
  exact h

theorem centered (hx : x ∈ D) (yn : y ≠ x) (zn : z ≠ x) (wn : w ≠ x)
    (no : ¬ alone x y z w) : quad x y z w := by
  obtain ⟨i,j,k,ok⟩ := base hx
  obtain ⟨ii,jj,kk,_,_,_,a,b,c,_,_,_,ck⟩ := of_decide_eq_true ok
  have hi : i ∈ I := mem_range.mpr ii
  have hj : j ∈ I := mem_range.mpr jj
  have hk : k ∈ I := mem_range.mpr kk
  obtain ⟨xi,xj,ij⟩ := crosses hi hj hx a
  obtain ⟨_,xk,ik⟩ := crosses hi hk hx b
  have jk := (crosses hj hk hx c).2.2
  have places {r : ℕ} (hr : r ∈ I) (xr : x ∈ row 2 r) :
      y ∈ row 2 r ∨ z ∈ row 2 r ∨ w ∈ row 2 r := by
    by_contra! no'
    exact no ⟨r,hr,xr,no'⟩
  have all :
      (y ∈ row 2 i ∧ z ∈ row 2 j ∧ w ∈ row 2 k) ∨
      (y ∈ row 2 i ∧ w ∈ row 2 j ∧ z ∈ row 2 k) ∨
      (z ∈ row 2 i ∧ y ∈ row 2 j ∧ w ∈ row 2 k) ∨
      (z ∈ row 2 i ∧ w ∈ row 2 j ∧ y ∈ row 2 k) ∨
      (w ∈ row 2 i ∧ y ∈ row 2 j ∧ z ∈ row 2 k) ∨
      (w ∈ row 2 i ∧ z ∈ row 2 j ∧ y ∈ row 2 k) := by
    have pi := places hi xi
    have pj := places hj xj
    have pk := places hk xk
    have a1 := ij y yn
    have a2 := ij z zn
    have a3 := ij w wn
    have b1 := ik y yn
    have b2 := ik z zn
    have b3 := ik w wn
    have c1 := jk y yn
    have c2 := jk z zn
    have c3 := jk w wn
    grind (splits := 15) only
  rcases all with ⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩
  · exact (full_ok hi hj hk ck p q r yn zn wn).1
  · exact swap_last (full_ok hi hj hk ck p q r yn wn zn).1
  · exact (full_ok hi hj hk ck p q r zn yn wn).2.1
  · exact (full_ok hi hj hk ck p q r zn wn yn).2.2
  · exact swap_last (full_ok hi hj hk ck p q r wn yn zn).2.1
  · exact swap_last (full_ok hi hj hk ck p q r wn zn yn).2.2

theorem four_law (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hw : w ∈ D)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (wx : w ≠ x) (wy : w ≠ y) :
    Four x y z w := by
  by_cases p : alone x y z w
  · by_cases q : alone y x z w
    · obtain ⟨i,hi,xi,yi,zi,wi⟩ := p
      obtain ⟨j,hj,yj,xj,zj,wj⟩ := q
      have d : i ≠ j := fun e => xj (e ▸ xi)
      apply enough2 hi hj d
      · exact ⟨iff_of_true xi yi,fun s => zi (s.mpr wi)⟩
      · exact ⟨iff_of_false xj (not_not.mpr yj),fun s => zj (s.mpr wj)⟩
    · have h := centered hy xy yz.symm wy q
      rw [quad,Nat.xor_comm (col y) (col x)] at h
      exact four_of_bits hx hy hz hw h
  · exact four_of_bits hx hy hz hw (centered hx xy.symm xz.symm wx p)
end Reed.Petal

/- FixedSeparates -/

namespace Reed
open Petal
theorem enough_filter (p : Finset ℕ → Prop) [f : DecidablePred p] (h : enough p) :
    2 ≤ ((I.image (row 2)).filter p).card := by
  have e : f = (fun U => Classical.propDecidable (p U)) := Subsingleton.elim _ _
  rw [e]
  exact h

theorem fixed_separates : separates (I.image (row 2)) := by
  classical
  intro x hx y hy z hz xy xz yz
  refine ⟨enough_filter _ (three_law hx hy hz xy.symm xz.symm),?_⟩
  intro w hw wx wy _
  exact enough_filter _ (four_law hx hy hz hw xy xz yz wx wy)
end Reed
