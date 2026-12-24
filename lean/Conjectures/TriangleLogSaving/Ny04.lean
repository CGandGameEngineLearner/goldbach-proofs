import Mathlib
import Conjectures.TriangleLogSaving.Ny04.Reduce
import Conjectures.TriangleLogSaving.Ny04.Tape
import Conjectures.TriangleLogSaving.Ny04.Sieve

/- SPDX-License-Identifier: Apache-2.0
For the KT05 array, a positive midpoint restricts all surviving sign
changes to a triangle. Eight left-null equations then control the two
erased coordinates. Projection orders verify the 3619 safe pairs.
Conversely the remaining pairs have witnesses: four constraints on
five variables suffice for the uniform families, and explicit integer
relations supply the other 32 pairs. The three-row common-point
condition is checked separately, including the lone exception.
The KT05 array is from dududuguo. The incidence and inverse checks
are adapted from goldbach-proofs Kc05 by xc01. See Data and Inv. -/

theorem Conjectures.TriangleLogSaving.Ny04 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 179
let tape : ℕ := 42882158278272246198175345406899331438663584563424123507168591702442936227917108602116411916505246020432297500161024591567147655782855953851707147949884084206848414780207601377169799983350178454356231229303226102604034200386786305662762014855540775621890032757538417029431214407408623063930654521596696296968003588509433521036295444484436624405963096181728095666226315080065890053178911382035151087902067715974246367153806168231541202509632058251889990678099054238140380520045410961363216814659897908596336023519074040673362746790232153497452915190846801914302784609695205483125513248803193621467291579552168523214762818306214358599005439336712273092527528883594943482287415992034413147485267868506423132442393262910108794251371814433336394248289175752561347340722316122095578467494860857123502433062141277101260846922256264697004792473329735529205714835523865229946777331605208391250664617788342602941359563779778065734560912416956349497547278194690480589280207173850490565073106862193824428610130399945071264207737113996616493735990006210360602262076475525041216767435619127517221886278887893240124374112361596766192159529051376488289451661530219507286959948402500449178993623752531694897207535358731534330303337421382336409482214443923702096874570362132965151583819902921792522387804156934679931482496842278324261363958025334192786375590852816740796883086497705351160731606016406468937192668773374992826233889706807800651972414523618850928615473310454316180598573082428614842781352867978520535503407820039857572944994024271115813321021771506152406498106757271720395912475119061980899183854153354847855542852249684495665072361908872281823403504406342794005908237620308620896992077761244126654871011076125117958327342560788764326628913935651421909469285007894941786475594828466043265337489508488604722185327169490125144253532202205626758930147715120331951690932457901469238044725997608198642860877714255090643313655522386370964661393636241826334819965000357176425953629191424819965358726978255671467290847238989343455469912651762751045579645998049171464515842216699146381033966923774943663467075445634750355291234199236306003171224706225853026166323790732564139500862073523060587197856832167875791484646371797772991926173228585015917986961253250124603685770337153178205829339303517096994644109333216954322955230153283646153833375798591886551204748788380385782884165249200929840670986001836814550776250835829938926589014256209155474394934778121782722628702359968963562753
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
let eqD := fun w v : ℕ → ℝ => ∀ x ∈ D, w x = v x
let pos := fun w : ℕ → ℝ => ∀ x ∈ D, 0 < w x
let K := Finset.Ico 28 179
let hit := fun (E : Finset ℕ) (w v : ℕ → ℝ) => pos w ∧ pos v ∧ ¬ eqD w v ∧
  ∀ i ∈ I \ E, (lin (row i) w)^2 = (lin (row i) v)^2
let through := fun x => K.filter fun i => x ∈ row i
let bad := (I.powersetCard 2).filter fun E => ∃ w v, hit E w v
let child := bad.filter fun E => E ⊆ K
let hub := child.filter fun E => ∃ x ∈ D, (through x).card = 3 ∧ Disjoint (through x) E ∧
  ∃ w v, hit E w v ∧ ∀ i ∈ (I \ E) \ through x, lin (row i) w = lin (row i) v
bad.card = 12312 ∧ child.card = 9693 ∧ child \ hub = {{31,138}}) := by
  intro D I tape row lin eqD pos K hit through bad child hub
  have er : ∀ i ∈ I, row i = XFour.r i := by
    intro i hi
    rw [← XFour.tapeOK i hi]
    apply Finset.ext
    intro x
    simp only [row,XFour.tapeRow,Finset.mem_filter]
    rfl
  have el : ∀ U w, lin U w = XFour.sc w U := by
    intro U w
    unfold lin XFour.sc
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : x ∈ U <;> simp only [h, ite_true,ite_false]
  have H : ∀ E w v, hit E w v ↔ XFour.hit E w v := by
    intro E w v
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    apply forall_congr'
    intro i
    simp only [Finset.mem_sdiff]
    constructor <;> intro h hi <;> specialize h hi
    · rw [el,el,er i hi.1] at h
      exact h
    · rw [el,el,er i hi.1]
      exact h
  have T : through = XFour.through := by
    funext x
    ext i
    simp only [through,XFour.through,Finset.mem_filter]
    apply and_congr_right
    intro hi
    rw [er i (Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)]
  have B : bad = XFour.bad := by
    ext E
    simp only [bad,XFour.bad,Finset.mem_filter,H]
    rfl
  have C : child = XFour.child := by
    ext E
    simp only [child,XFour.child,B,Finset.mem_filter]
    rfl
  have U : hub = XFour.hub := by
    ext E
    simp only [hub,XFour.hub,XFour.rooted,C,Finset.mem_filter,H,T]
    apply and_congr Iff.rfl
    apply exists_congr
    intro x
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    apply and_congr Iff.rfl
    apply exists_congr
    intro w
    apply exists_congr
    intro v
    apply and_congr Iff.rfl
    apply forall_congr'
    intro i
    simp only [Finset.mem_sdiff]
    constructor <;> intro h hi <;> specialize h hi
    · rw [el,el,er i hi.1.1] at h
      exact h
    · rw [el,el,er i hi.1.1]
      exact h
  rw [B,C,U]
  have cert := XFour.solution (XFour.nohit XFour.safe_proj XFour.tri_independent)
  refine ⟨cert.1,cert.2.1,?_⟩
  ext E
  have hh := Finset.ext_iff.mp cert.2.2 E
  simp only [Finset.mem_sdiff,Finset.mem_singleton] at hh ⊢
  simpa only [Finset.ext_iff,Finset.mem_insert,Finset.mem_singleton] using hh
