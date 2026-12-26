import Mathlib
import Conjectures.TriangleLogSaving.Od01.Relation
import Conjectures.TriangleLogSaving.Od01.Space

/- PetalData -/

namespace Reed.Petal
def three : ℕ := 166663494486239997282947251009790282618293174335313087828366477859274500336096338307391700733536458463585283526151286420423734305738656273295234167074393518435660277527454162831796813234531461913447710965751217656473233170350522800803068494159511188868439517124146229029789979928088099327825844046692390417109699623902099690603530689185936349633176591890470163166022677047533666699296985696781958837281520096514347227676345863694328740687427255221337786628916675575827913920084902790130178021093467674176007116092251365708891510873972780476524762255283704000745471758070164429949022578223850319097802665654301479345916628943408992741049914027137108774033620929925694270068170071147528904569840945638295095157091193698515854176626762314529456592702381693051205088163962756575473865678399970392284805059846272456381022916625626463705801651127791113154756299871334335084803606911717034414305738729173900794521808128536833289578583851100443440281902349642680366741770619313832501403760358501047355565606838468555193097057572346861241626676815184928262715245076786079441618228005484445215511206971105643012998162530655283962274985960472874881967297008270960426052210016250619977917275187152972632963962371578794961105081995465636778096794638
def six : ℕ := 44840068257934684564161046730811109029471770034760119137118706290739226949186248628134117103103011041156847002479971342977384630520565852262498199961119168950561402078884932681272415590002965016337797495602931306509347226976337942172683166644615041304573111969671809679139198243321588895035026069500772239228879344074868924225158205148766979702732486247383770669413855037467732967011173775667315807414364613652498105288280462622602572906134624375427621358753187553310164837392381740106920885950838150948001255652943759231355779198354553274732174151195860441946500682418615233673609965603742638739300667935931917117538217937753942992395582743741070267102918135808800771364784158359995545637633391808657015691889473890523136206611986579783133482548520079807212420060784785685795372741070522509274276546656751960727656741713449196761089917592548870467709167901545897342648685623389693148213663267849533481471815762016856537209109513239415573418203798423003793416277666458528457036426153554249409077474019733660388318534404861731658967539136699958902528415106903653524318653475496579528715730014978347147207104505183338176892657902726799486060960155867498147459949678030790947028467021366123532915060231249039248910077850843080756624128112294086000632137108757179340800199484935772708723270865303434734462488269773794403845999265542357093549648796954240034027725638511752314930386906954664325903623236955121478413891187616474992766207300851023962185846671223163608517584370358967792169105119809569602051826959288125897074013045019435187997202606196278812317746490618964446868859559694093268343714730991658701557630686918639677646177844460009126208065615923151764058058912790340033623447029576987790306546061352857446160662213743915580537028734126927550604068995215608740099671692472694343429912500044602722924821477389201858187020543465291624010617689242225966635692929111677636114038841253141132926748610161627114538563476212295851436127179391609510930102476634611510263616184468035839400430276263827587141741083273839146904200638548182412061605515197311408291312885264674251390581878317564617498528852777891561770424255092966729909127658677489081403553987515804817209332131997641036657013722081854951009788197015101832188681622479495441626767849946356746484514119410107172087565578216150918220006170751654787454980508627873769220677503756750383037545375431518519917876056450452208519943995675795864858590307143675052472291020947646034387766825453881674267084297600371527432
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
