-- Adapted from the community proof Conjectures.LanglandsBridges.V4EquivariantRootModelIsomorphism.CellLiftIso in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob d29011a18eb723321d3bf5c8433b0c67b76b85e0.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4EquivariantRootModelIsomorphism.BaseIso
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4EquivariantRootModelIsomorphism.SpreadIso
namespace IsoPair
noncomputable section
open Orbit4 PinnedJet PinBundle PinRigidity PinKernel PinWord FL
open ResearchSupport.Defs.Ramanujan.PinOnlyC3 PinRead IsoRead MvPolynomial
open PinPair (lower_tri lower_family upper_family get_diag tri_flip regular)
variable {K : Type} [Field K] [IsAlgClosed K] {n m r : ℕ}
    {G : Subgroup (Sq K n)ˣ} {F : Subgroup (Sq K m)ˣ}
    {T : TorusChart r G} {S : TorusChart r F}
    {w : Fin n → Xr r} {d : Fin m → Xr r} {R : Finset (Xr r × Xr r)}
    {Δ : Finset (Xr r)} {c : Xr r → Xr r}
    {p : Xr r → Sq K n} {q : Xr r → Sq K m}
    {U V : Xr r → K → G} {Y Z : Xr r → K → F}
    {H H' : Weight r →+ ℤ}


variable {I : Type} {P Q : I → K → G × F}
    {A : Type} {X₀ : A → (Sq K n)ˣ} {o : A}
lemma map_read {W : A → G × F}
    (hr : SingleRead Δ U Y) (hf : ∀ a, W a ∈ family (pairCurves Δ U Y))
    (hx : MapFr X₀ o (fun a => (W a).1.val)) :
    AcrossFr X₀ o (fun a => (W a).2.val) := by
  intro i
  obtain ⟨p,hp⟩ := hr i
  exact (Fr.poly p (y := fun a => point (W a).1.val) hx).congr (fun a => hp _ (hf a))

lemma paired_torus_poly (hg : Model G w R) (F : Subgroup (Sq K m)ˣ) (d : Fin m → Xr r) :
    ∀ i : Idx m, ∃ p : MP K n, ∀ z ∈ pairedT G F w d,
      eval (point z.1.val) p = point z.2.val i := by
  have entries (i j : Fin m) : ∃ p : MP K n, ∀ z ∈ pairedT G F w d,
      eval (point z.1.val) p = z.2.val.val i j := by
    by_cases hij : i = j
    · subst j
      obtain ⟨p,hp⟩ := PinMatrix.torus_polynomial (k := K) hg.2.2.2.1 (d i)
      refine ⟨p,?_⟩
      rintro z ⟨t,ht,hz⟩
      rw [hz,tor,Matrix.diagonal_apply_eq]
      exact hp t z.1.val ht
    · refine ⟨0,?_⟩
      rintro z ⟨_,_,hz⟩
      rw [map_zero,hz,tor,Matrix.diagonal_apply_ne _ hij]
  rintro ⟨a,i,j⟩
  obtain ⟨p,hp⟩ := entries i j
  cases a
  · refine ⟨PinDense.rev p,?_⟩
    intro z hz
    change PinDense.ev _ z.1.val = _
    rw [PinDense.ev_rev]
    exact hp z⁻¹ ((pairedT G F w d).inv_mem hz)
  · exact ⟨p,hp⟩

lemma read_torus (hg : Model G w R) {W : A → G × F}
    (hf : ∀ a, W a ∈ pairedT G F w d)
    (hx : MapFr X₀ o (fun a => (W a).1.val)) :
    AcrossFr X₀ o (fun a => (W a).2.val) := by
  intro i
  obtain ⟨p,hp⟩ := paired_torus_poly hg F d i
  exact (Fr.poly p (y := fun a => point (W a).1.val) hx).congr (fun a => hp _ (hf a))

/-- Three independent entries from the left, torus and right factors. -/
abbrev Triples (D : Subgroup (G × F)) (P Q : I → K → G × F) :=
  ↥(family Q) × ↥D × ↥(family P)

variable {D : Subgroup (G × F)}
def word (x : Triples D P Q) : G × F := x.1.val * x.2.1.val * x.2.2.val

lemma word_one : word (1 : Triples D P Q) = 1 := by
  change 1 * 1 * (1 : G × F) = 1
  simp

def CellRead (D : Subgroup (G × F)) (P Q : I → K → G × F) :=
  AcrossFr (fun x : Triples D P Q => (word x).1.val) 1 (fun x => (word x).2.val)

lemma gauss_read (hg : Model G w R)
    (h : Rules (pairedT G F w d) (pairCurves Δ U Y) (pairCurves Δ V Z))
    (l : Fin n → ℤ)
    (hl : ∀ i a, Lower l (pairCurves Δ V Z i a).1.val.val)
    (hr : ∀ i a, Upper l (pairCurves Δ U Y i a).1.val.val)
    (hu : SingleRead Δ U Y) (hv : SingleRead Δ V Z) :
    CellRead (pairedT G F w d) (pairCurves Δ U Y) (pairCurves Δ V Z) := by
  let T := Triples (pairedT G F w d) (pairCurves Δ U Y) (pairCurves Δ V Z)
  let W : T → (Sq K n)ˣ := fun x => (word x).1.val
  let L : T → G × F := fun x => x.1.val
  let M : T → G × F := fun x => x.2.1.val
  let H : T → G × F := fun x => x.2.2.val
  have hL (z) (hz : z ∈ family (pairCurves Δ V Z)) : tri l (fun i j => z.1.val.val i j) :=
    lower_tri (lower_family (MonoidHom.fst G F) h.invV (l := l) hl z hz)
  have hR (z) (hz : z ∈ family (pairCurves Δ U Y)) : tri l (fun i j => z.1.val.val j i) :=
    lower_tri (upper_family (MonoidHom.fst G F) h.invU (l := l) hr z hz)
  have hD (z) (hz : z ∈ pairedT G F w d) :
      z.1.val.val = Matrix.diagonal (fun i => z.1.val.val i i) := by
    obtain ⟨_,ht,_⟩ := hz
    exact get_diag ht
  obtain ⟨a,b',c'⟩ := PinRead.read_factors (X := W) (o := (1 : T)) (w := l)
    (Y := fun x => (L x).1.val) (B := fun x => (M x).1.val) (Z := fun x => (H x).1.val)
    (fun _ => rfl) (fun x => hL _ x.1.property) (fun x => hR _ x.2.2.property)
    (fun x => tri_flip (hL (L x)⁻¹ ((family _).inv_mem x.1.property)))
    (fun x => tri_flip (hR (H x)⁻¹ ((family _).inv_mem x.2.2.property)))
    (fun x => hD _ x.2.1.property)
    (fun x => hD (M x)⁻¹ ((pairedT G F w d).inv_mem x.2.1.property)) rfl
  have left := map_read (W := L) hv (fun x => x.1.property) a
  have mid := read_torus (W := M) (d := d) hg (fun x => x.2.1.property) b'
  have right := map_read (W := H) hu (fun x => x.2.2.property) c'
  exact (left.mul mid).mul right

lemma regular_coord {L : Type} [Group L] {D : Subgroup L} {P Q : I → K → L}
    (p : L →* G) (h : Rules D P Q)
    (hp : ∀ i, ∃ T, Along (p ∘ Q i) T) (a : Idx n) :
    Regular Q (fun z => point (p z).val a) := by
  rcases a with ⟨b,i,j⟩
  cases b
  · intro x y u
    obtain ⟨q,hq⟩ := regular p hp i j y⁻¹ x⁻¹ u
    refine ⟨q.comp (-Polynomial.X),?_⟩
    intro t
    rw [Polynomial.eval_comp,Polynomial.eval_neg,Polynomial.eval_X,← hq]
    change (p (x * Q u t * y)).val.inv i j = PinPair.m p _ i j
    have eq : y⁻¹ * Q u (-t) * x⁻¹ = (x * Q u t * y)⁻¹ := by
      rw [mul_inv_rev,mul_inv_rev,h.invV,mul_assoc]
    rw [eq,PinPair.m,map_inv]
    rfl
  · exact regular p hp i j

lemma regular_eval {L : Type} [Group L] {D : Subgroup L} {P Q : I → K → L}
    (p : L →* G) (h : Rules D P Q)
    (hp : ∀ i, ∃ T, Along (p ∘ Q i) T) (q : MP K n) :
    Regular Q (fun z => eval (point (p z).val) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa only [eval_C] using regular_const Q a
  | add f g hf hg =>
    intro x y i
    obtain ⟨a,ha⟩ := hf x y i
    obtain ⟨b,hb⟩ := hg x y i
    refine ⟨a+b,?_⟩
    intro t
    change eval (point (p (x * Q i t * y)).val) (f + g) = _
    rw [map_add,Polynomial.eval_add]
    exact congrArg₂ (· + ·) (ha t) (hb t)
  | mul_X f j hf =>
    simpa only [map_mul,eval_X] using hf.mul (regular_coord p h hp j)

lemma fraction_of_cell [Infinite K] (h : Rules D P Q)
    (hv : ∀ i, (∃ p, Along (fun a => (Q i a).1) p) ∧ (∃ p, Along (fun a => (Q i a).2) p))
    (hr : CellRead D P Q) :
    IsoSpread.Fraction (Subgroup.closure (gens D P Q)) := by
  classical
  unfold CellRead IsoRead.AcrossFr PinRead.Fr at hr
  choose p q hq hp using hr
  have hn (i : Idx m) : eval (base K n) (q i) ≠ 0 := by
    have he := hq i
    change eval (point (word (1 : Triples D P Q)).1.val) (q i) ≠ 0 at he
    rw [word_one] at he
    exact he
  have iden (i : Idx m) (z) (hz : z ∈ Subgroup.closure (gens D P Q)) :
      eval (point z.1.val) (p i) = point z.2.val i * eval (point z.1.val) (q i) := by
    have h1 := regular_eval (MonoidHom.fst G F) h (fun j => (hv j).1) (p i)
    have h2 := regular_eval (MonoidHom.fst G F) h (fun j => (hv j).1) (q i)
    have h3 := regular_coord (MonoidHom.snd G F) h (fun j => (hv j).2) i
    apply sub_eq_zero.mp
    refine PinWord.dense h (h1.sub (h3.mul h2)) ?_ hz
    rintro _ ⟨l,hl,d,hd,r,hr',rfl⟩
    exact sub_eq_zero.mpr (hp i (⟨l,hl⟩,⟨d,hd⟩,⟨r,hr'⟩))
  refine ⟨∏ i, q i, fun i => p i * ∏ j ∈ Finset.univ.erase i, q j,?_,?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)
  intro y i
  rw [map_mul,iden i _ y.property, ← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i),
    map_mul]
  ring

theorem extend (hg : Model G w R) (hf : Model F d R)
    (hd : IsoSpread.Dense (J w d Δ U V Y Z))
    (hr : Rules (pairedT G F w d) (pairCurves Δ U Y) (pairCurves Δ V Z))
    (l : Fin n → ℤ)
    (hl : ∀ i a, Lower l (pairCurves Δ V Z i a).1.val.val)
    (hu : ∀ i a, Upper l (pairCurves Δ U Y i a).1.val.val)
    (hp : ∀ i, (∃ p, Along (fun a => (pairCurves Δ V Z i a).1) p) ∧
      (∃ p, Along (fun a => (pairCurves Δ V Z i a).2) p))
    (hu' : SingleRead Δ U Y) (hv' : SingleRead Δ V Z) :
    ∃ (e : G →* F) (P : Idx m → MP K n),
      (∀ (x : G) i, MvPolynomial.eval (point x.val) (P i) = point (e x).val i) ∧
      ∀ z : ↥(J w d Δ U V Y Z), e z.val.1 = z.val.2 := by

  apply IsoSpread.spread hg.2.1 hf.2.1 hd
  exact fraction_of_cell hr hp (gauss_read hg hr l hl hu hu' hv')


end
end IsoPair
