import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.ArithPlace2
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelCube
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelTensorHeight
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelTensorPrice
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelTensorPrice2
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.TensorPrice
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B01
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B04
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B05
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B06
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B07
import Conjectures.Bsd.UpperFlatsBarrierOfEucV1.B08

/-!
Coarse module `B09` for `Conjectures.Bsd.UpperFlatsBarrierOfEucV1`
(`L-bsd-upper-flats-barrier-of-euc-v1`).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI.NumberTheory.Transcendence.TensorRate.Copy.Cost
  OAI.NumberTheory.Transcendence.TensorRate.LabelCopyBound
  OAI.NumberTheory.Transcendence.TensorRate.JointConvexityProofs
  OAI.NumberTheory.Transcendence.TensorRate.RecessionProofs
  OAI.NumberTheory.Transcendence.TensorRate.Triangle
  OAI.NumberTheory.Transcendence.TensorRate.TriangleWidthLawProofs
  OAI.NumberTheory.Transcendence.TensorRate.ProfileSpanProofs
  OAI.NumberTheory.HeckeWeil.T.Exact.Convert
  OAI.NumberTheory.HeckeWeil.T.Coffer.Places
  OAI.NumberTheory.HeckeWeil.T.Coffer.Local
  OAI.NumberTheory.HeckeWeil.T.Coffer.Vault
  OAI.NumberTheory.HeckeWeil.T.Coffer.Cash
  OAI.NumberTheory.HeckeWeil.T.Coffer.Stripe
  OAI.NumberTheory.HeckeWeil.T.Coffer.Discount
  OAI.NumberTheory.HeckeWeil.T.Cube.Grid
-/


/-! ### OAI.NumberTheory.Transcendence.TensorRate.Copy.Cost -/
/-!
# Exact and approximate copying

Separable masks bound the cost of copying over infinite fields and under Euclidean perturbations.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice
open scoped Classical

namespace Copy.LabelMask

variable {K S X J A B : Type} [Field K]

lemma extract [Nonempty J] (L : Layout S X) (s : S) (P : X → J → Prop)
    (h : ∀ x y j k, P x j → P y k → L.rel s x y → j = k) :
    ∃ r, L.At s r ∧ ∀ x j, P x j → r x = j := by
  obtain ⟨r,f,g,-⟩ := readable S X J L s Classical.ofNonempty P h
  exact ⟨r,f,g⟩

/-- Remove affine errors. -/
lemma homogenize (c : ℝ) {x y : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, ∀ n : ℕ, n*x ≤ n*(y+ε*c) + d) : x ≤ y := by
  by_contra! hx
  obtain ⟨ε,hε,e⟩ : ∃ ε : ℝ, 0 < ε ∧ ε*c < x-y := by
    obtain ⟨ε,hε,e⟩ := exists_between (div_pos (sub_pos.mpr hx)
      (show 0 < |c|+1 by positivity))
    exact ⟨ε,hε,(mul_le_mul_of_nonneg_left
      (show c ≤ |c|+1 by linarith only [le_abs_self c]) hε.le).trans_lt <|
        (lt_div_iff₀ (by positivity)).mp e⟩
  obtain ⟨d,hd⟩ := h ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (d/(x-y-ε*c))
  linarith only [(div_lt_iff₀ (by linarith only [e])).mp hn, hd n]

lemma many [Infinite K] [Finite X] [Fintype A] [Fintype B] [Nonempty A]
    [Fintype J] [Nonempty J]
    (p : Price K S) (a : A → S) (b : B → S)
    (L : Layout S X) (t : X → K) (j : X → J)
    (read : ∀ i x y, t x ≠ 0 → t y ≠ 0 → L.rel (a i) x y → j x = j y) :
    let M := L.prod (Layout.shared b J)
    let y (z : X × (B → J)) := if ∀ k, z.2 k = j z.1 then t z.1 else 0
    p (tensorObj M y) ≤ p (tensorObj L t) + (p.width (Sum.elim a b) - p.width a)*bits J := by
  intro M y
  by_cases hy : tensorObj M y = 0
  · simp only [hy, Price.zero]
    refine add_nonneg (p.nonneg _) (mul_nonneg (sub_nonneg.mpr <| p.width_mono ?_)
      (bits_nonneg _))
    rintro _ ⟨i,rfl⟩
    exact ⟨Sum.inl i, rfl⟩
  choose r hr er using fun i => extract L (a i) (fun x k => t x ≠ 0 ∧ j x = k)
    (by rintro x z _ _ ⟨hx,rfl⟩ ⟨hz,rfl⟩; exact read i x z hx hz)
  apply homogenize (p.width (Sum.elim a b)*bits J)
  intro ε hε
  obtain ⟨c,hc⟩ := masks K a b hε
  refine ⟨p.width (Sum.elim a b)*c, fun n => ?_⟩
  obtain ⟨P,chk,hP⟩ := hc (Fin n → J)
  let s := Finset.univ.image (Sum.elim a b)
  have ha (i) : a i ∈ s := Finset.mem_image.mpr ⟨Sum.inl i,Finset.mem_univ _,rfl⟩
  have hb (i) : b i ∈ s := Finset.mem_image.mpr ⟨Sum.inr i,Finset.mem_univ _,rfl⟩
  have affineBudget := Fits.mul ((fits_self p (tensorObj L t)).pow n) (hP.cost (sites_supp ha hb) p)
  rw [← width_value p (g := Sum.elim a b) (by simp [s])] at affineBudget
  let catalyst := (Raw.label K a (Fin n → J)).obj
  have get : (((tensorObj L t)^n) *
      tensorObj (sites a b _) (fun z => if P z then (1:K) else 0)).Res
      ((tensorObj M y)^n * catalyst) := by
    change Obj.Res _ (_ * tensorObj (Layout.shared a _) (shared A (Fin n → J) K))
    rw [← tensorObj_power, ← tensorObj_power, ← tensorObj_prod, ← tensorObj_prod]
    apply res_pull (f := fun z => ((fun d => (z.1 d).1),
      (fun i d => r i (z.1 d).1), (fun k d => (z.1 d).2 k), z.2))
    · intro s x x' h
      refine ⟨fun d => (h.1 d).1, ?_, ?_, h.2⟩
      · rintro i rfl
        exact funext fun d => hr i _ _ (h.1 d).1
      exact fun k e => funext fun d => (h.1 d).2 k e
    · rintro ⟨z,u⟩
      simp only [tmul_apply, tpow_apply]
      by_cases nz : ∀ d, t (z d).1 ≠ 0
      · simp only [er _ _ _ ⟨nz _,rfl⟩, chk, shared, y]
        simp [Finset.prod_ite_zero, funext_iff, forall_comm (α := B) (β := Fin n)]
        rw [← ite_and]
        congr 1
        exact propext and_comm
      · obtain ⟨d,hd⟩ := not_forall.mp nz
        have h := not_ne_iff.mp hd
        have h' : y (z d) = 0 := by simp [y,h]
        rw [Finset.prod_eq_zero (Finset.mem_univ d) h',
          Finset.prod_eq_zero (Finset.mem_univ d) h, zero_mul, zero_mul]
  have pay := ((affineBudget.res get).cancel (Raw.label_ne _ _ _)) (pow_ne_zero _ hy)
  dsimp only [catalyst] at pay
  rw [p.pow, p.label, bits_fun, Nat.card_fin] at pay
  linarith only [pay]

end Copy.LabelMask

theorem LabelCopyBound.of_prerequisites : LabelCopyBound where
  copy {K S X J A B} _ _ _ _ _ _ _ _ p L t a b read := by
    let := Fintype.ofFinite A
    let := Fintype.ofFinite B
    obtain ⟨o⟩ := ‹Nonempty A›
    obtain ⟨j,_,e⟩ := Copy.LabelMask.extract L (a o) (fun x k => t k x ≠ 0)
      (fun x y j k => read o j k x y)
    let v := ∑ k, t k
    have off x k (h : k ≠ j x) : t k x = 0 :=
      not_ne_iff.mp fun g => h (e x k g).symm
    have hv x : v x = t (j x) x := by
      unfold v
      rw [Finset.sum_apply,Fintype.sum_eq_single (j x)]
      exact off x
    have h := Copy.LabelMask.many p a b L v j fun i x y hx hy =>
      read i _ _ x y ((hv x) ▸ hx) ((hv y) ▸ hy)
    refine le_trans (p.res ?_) h
    unfold stamp
    apply Copy.res_pull (Layout.local_id _)
    intro z
    rw [Finset.sum_apply, Fintype.sum_eq_single (j z.1)]
    · simp [funext_iff,hv]
    · intro k hk
      simp [off _ _ hk]

namespace Copy.LabelMask

lemma compress {X J : Type} [Fintype X] [Fintype J] [Nonempty J] (j : X → J) :
    ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (f : J → D),
      bits D ≤ bits X ∧ bits D ≤ bits J ∧ Set.InjOn f (Set.range j) := by
  cases isEmpty_or_nonempty X with
  | inl h =>
    refine ⟨Unit, inferInstance, inferInstance, fun _ => (), ?_⟩
    simp [bits_subsingleton,bits_nonneg]
    rintro _ ⟨x,_⟩; exact isEmptyElim x
  | inr h =>
    have : Nonempty (Set.range j) := (Set.range_nonempty j).to_subtype
    obtain ⟨f,hf⟩ := Subtype.val_injective (p := fun y => y ∈ Set.range j) |>.hasLeftInverse
    have size (I : Type) [Fintype I] [Nonempty I]
        (e : Fintype.card (Set.range j) ≤ Fintype.card I) : bits (Set.range j) ≤ bits I :=
      (bits_le_iff ..).mpr (by rw [rpow_bits]; exact_mod_cast e)
    refine ⟨_,inferInstance,inferInstance,f,
      size X (Fintype.card_range_le _), size J (Fintype.card_subtype_le _), ?_⟩
    intro x hx y hy e
    exact congrArg Subtype.val <| show (⟨x,hx⟩ : Set.range j) = ⟨y,hy⟩ by
      rw [← hf ⟨x,hx⟩, ← hf ⟨y,hy⟩]; exact e

variable (K E : Type) [RCLike K] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open Interpolation

theorem approx {s a : Finset E} {y : E} (ha : a.Nonempty) (hsa : a ⊆ s) (hy : y ∈ s)
    {η : ℝ} (hη : 0 < η) :
    ∃ d : ℝ, ∀ R cap u : ℝ, 0 ≤ cap → R ≤ cap → 0 ≤ u → W s*(η*R+d) ≤ u →
      CopyAtSite K s a y R cap u := by
  have := ha.to_subtype
  let α : a → E := fun i => i.val
  let b : Unit → E := fun _ => y
  obtain ⟨d,hd⟩ := masks K α b hη
  use |d|
  intro R cap u hcap hc hpos hu
  have ha' := Finset.insert_subset hy hsa
  by_cases g : y ∈ a ∨ a.card = 1
  · exact simple K ha' g hcap hpos
  intro X J _ _ _ hX j
  obtain ⟨D,_,_,f,len,bitsD,inj⟩ := compress j
  obtain ⟨P,chk,hP⟩ := hd D
  let r := Bundle.single α D
  have h₁ := (le_min len bitsD).trans hX
  have rr : Returned s cap r :=
    ⟨Bundle.single_on _ _ (fun i => hsa i.property), fun _ => Subtype.val_injective,
      (Bundle.single_load _ _).trans_le (h₁.trans hc)⟩
  have supp : (sites α b D).supp ⊆ (↑(insert y a) : Set E) :=
    sites_supp (fun i => Finset.mem_insert_of_mem i.property) (fun _ => Finset.mem_insert_self ..)
  obtain ⟨F,t,n,cost,res⟩ := hP.supply supp
  let read (v : ((a → J) × J) × r.Index) : Table a Unit D :=
    ((fun i => f (v.1.1 i)),(fun _ => f v.1.2), Bundle.unwrap α D v.2)
  let m v := decide (P (read v) ∧ v.1.2 ∈ Set.range j)
  have ie : Finset.univ.image α = a := by ext; simp [α]
  refine ⟨r,m,F,t,n, MaskBounds.slip ?_ ha'⟩
  refine {
    returned := rr
    at_readers _ := ie
    good := ?_
    sparse _ h := (of_decide_eq_true h).2
    supply := res.trans ?_
    charge := ?_
    local_case h := (g (.inl h)).elim
    wire_case h := (g (.inr h)).elim
  }
  · intro x l k
    simp only [m,read,decide_eq_true_eq,chk]
    constructor
    · rintro ⟨⟨h,agree⟩,hl⟩
      exact ⟨inj hl ⟨_,rfl⟩ (h ()), fun i => agree⟩
    rintro ⟨rfl,agree⟩
    exact ⟨⟨fun _ => rfl, agree ()⟩,⟨_,rfl⟩⟩
  · refine restrict (f := read) ?_
      (m := fun v => if v.1.2 ∈ Set.range j then 1 else 0) ?_ ?_
    · intro z v w e
      refine ⟨?_,?_, Bundle.unwrap_local α D z e.2⟩
      · rintro i rfl
        exact congrArg f (e.1.1 i rfl)
      · rintro i rfl
        exact congrArg f (e.1.2 rfl)
    · apply Layout.At.pure (s := y)
      intro v w e
      simp only [e.1.2 rfl]
    · intro v
      by_cases hv : P (read v) <;> simp [m,hv]
  rw [Bundle.single_charge,ie]
  have hR := (bits_nonneg D).trans h₁
  have pay : W (insert y a) * (η * bits D + d) ≤ u := by
    refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₁ hη.le)
      (le_abs_self d)) (W_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (W_mono ha') (by positivity)).trans hu)
  linarith only [pay,mul_le_mul_of_nonneg_left cost (W_nonneg (insert y a)),
    mul_le_mul_of_nonneg_left bitsD
      (sub_nonneg.mpr (W_mono (Finset.subset_insert y a)))]

open Filter

theorem clone : CopyBound K E := by
  intro s R ε hε
  obtain ⟨η,hη,e⟩ := exists_between (div_pos hε (show 0 < |W s * R|+1 by positivity))
  have pos : 0 < ε-η*(W s * R) := by
    linarith only [(lt_div_iff₀ (by positivity)).mp e, hη,
      mul_le_mul_of_nonneg_left (le_abs_self (W s * R)) hη.le]
  use ⌈R⌉₊
  apply eventually_atTop.1
  simp_rw [show ∀ a : Finset E, ∀ P : Prop, (a.Nonempty → a ⊆ s → P) =
      (a ∈ s.powerset.filter Finset.Nonempty → P) from by
        intro a P; simp [and_comm, and_imp]]
  apply (eventually_all_finset _).mpr
  intro a ha
  simp only [Finset.mem_filter,Finset.mem_powerset] at ha
  apply (eventually_all_finset _).mpr
  intro y hy
  obtain ⟨d,h⟩ := approx K E ha.2 ha.1 hy hη
  filter_upwards [tendsto_natCast_atTop_atTop (R := ℝ)
    (eventually_ge_atTop (W s*d/(ε-η*(W s*R))))] with n hn
  apply h
  · positivity
  · exact mul_le_mul_of_nonneg_right (Nat.le_ceil R) (by positivity)
  · positivity
  linarith only [(div_le_iff₀ pos).mp hn]

end Copy.LabelMask

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.LabelCopyBound -/
public section

theorem ErhDzBsd.NumberTheory.Transcendence.TensorRate.LabelCopyBound.holds :
    ErhDzBsd.NumberTheory.Transcendence.TensorRate.LabelCopyBound :=
  @ErhDzBsd.NumberTheory.Transcendence.TensorRate.LabelCopyBound.of_prerequisites

/-! ### OAI.NumberTheory.Transcendence.TensorRate.JointConvexityProofs -/
public section

theorem ErhDzBsd.NumberTheory.Transcendence.TensorRate.PriceCorrespondence.holds :
    ErhDzBsd.NumberTheory.Transcendence.TensorRate.PriceCorrespondence :=
  @ErhDzBsd.NumberTheory.Transcendence.TensorRate.PriceCorrespondence.of_prerequisites

theorem ErhDzBsd.NumberTheory.Transcendence.TensorRate.Placements.holds :
    ErhDzBsd.NumberTheory.Transcendence.TensorRate.Placements :=
  @ErhDzBsd.NumberTheory.Transcendence.TensorRate.Placements.of_prerequisites

theorem ErhDzBsd.NumberTheory.Transcendence.TensorRate.WidthScale.holds :
    ErhDzBsd.NumberTheory.Transcendence.TensorRate.WidthScale :=
  @ErhDzBsd.NumberTheory.Transcendence.TensorRate.WidthScale.of_prerequisites

theorem ErhDzBsd.NumberTheory.Transcendence.TensorRate.PriceHull.holds :
    ErhDzBsd.NumberTheory.Transcendence.TensorRate.PriceHull :=
  @ErhDzBsd.NumberTheory.Transcendence.TensorRate.PriceHull.of_prerequisites

theorem ErhDzBsd.NumberTheory.Transcendence.TensorRate.JointConvexity.holds :
    ErhDzBsd.NumberTheory.Transcendence.TensorRate.JointConvexity :=
  @ErhDzBsd.NumberTheory.Transcendence.TensorRate.JointConvexity.of_prerequisites
    (@ErhDzBsd.NumberTheory.Transcendence.TensorRate.PriceHull.holds)

/-! ### OAI.NumberTheory.Transcendence.TensorRate.RecessionProofs -/
public section

theorem ErhDzBsd.NumberTheory.Transcendence.TensorRate.Recession.holds :
    ErhDzBsd.NumberTheory.Transcendence.TensorRate.Recession :=
  @ErhDzBsd.NumberTheory.Transcendence.TensorRate.Recession.of_prerequisites
    (@ErhDzBsd.NumberTheory.Transcendence.TensorRate.PriceHull.holds)

/-! ### OAI.NumberTheory.Transcendence.TensorRate.Triangle -/
/-!
# Width on triples

As referenced in the proof of Lemma 4.3, use coordinate restriction
with a Behrend set. Standard triangle construction; compare mathlib
`Combinatorics.Extremal.RuzsaSzemeredi`. Thus we don't need
degeneration for this (compare OAI/LinearAlgebra/SpectralBooks/
TriangleSemiperimeter for its formalism, Tensor.Price.Width over ℂ).
-/

namespace ErhDzBsd.NumberTheory.Transcendence.TensorRate

open Tensor ErhDzBsd.NumberTheory.Transcendence.Schanuel TensorPrice
open scoped Classical

variable {K S : Type} [Field K]

namespace Triple

lemma pull {n : ℕ} {s : Finset ℕ}
    (hn : s ⊆ Finset.range n) (free : ThreeAPFree (s : Set ℕ))
    (a : Fin 3 → S) :
    let W := Fin (3*n)
    ((Raw.edge K (a 0) (a 1) W).obj * (Raw.edge K (a 1) (a 2) W).obj *
      (Raw.edge K (a 2) (a 0) W).obj).Res
      (Raw.label K a (Fin n × s)).obj := by
  intro W
  rw [← Raw.prod_obj, ← Raw.prod_obj, Obj.res_obj]
  let V := Fin n × s
  have short (i : V) : i.2.val < n := Finset.mem_range.mp (hn i.2.property)
  let b (i : V) : W := ⟨i.1, by omega⟩
  let c (i : V) : W := ⟨i.1.val + i.2.val, by have := short i; omega⟩
  let d (i : V) : W := ⟨i.1.val + 2*i.2.val, by have := short i; omega⟩
  let u := ((Raw.edge K (a 0) (a 1) W).prod (Raw.edge K (a 1) (a 2) W)).prod
    (Raw.edge K (a 2) (a 0) W)
  change u.lay.Res u.val (Layout.shared a V) (shared _ _ _)
  let f (x : Fin 3 → V) : u.X := (((b (x 0),b (x 1)),(c (x 1),c (x 2))),d (x 2),d (x 0))
  have valid (x : Fin 3 → V) :
      (b (x 0) = b (x 1) ∧ c (x 1) = c (x 2) ∧ d (x 2) = d (x 0)) ↔
      ∀ i j, x i = x j := by
    refine ⟨?_,fun h => ⟨congrArg _ (h ..), congrArg _ (h ..), congrArg _ (h ..)⟩⟩
    simp only [b, c, d, W, Fin.mk.injEq]
    rintro ⟨e₀,e₁,e₂⟩
    have e := free (x 1).2.property (x 0).2.property (x 2).2.property (by omega)
    have q (i) : x i = x 0 := by
      apply Prod.ext
      · apply Fin.ext; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> omega
      apply Subtype.ext; rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> omega
    exact fun i j => (q i).trans (q j).symm
  have eq : shared (Fin 3) V K = fun x => u.val (f x) := by
    funext x
    change _ = wire W K (b (x 0),b (x 1)) * wire W K (c (x 1),c (x 2)) *
      wire W K (d (x 2),d (x 0))
    simp only [wire, ite_mul, one_mul, zero_mul, ← ite_and, and_assoc, valid, shared]
    split_ifs <;> rfl
  rw [eq]
  refine Layout.res_pull _ (fun _ _ _ h => ?_)
  exact ⟨⟨⟨fun e => congrArg b (h 0 e), fun e => congrArg b (h 1 e)⟩,
    fun e => congrArg c (h 1 e), fun e => congrArg c (h 2 e)⟩,
    fun e => congrArg d (h 2 e), fun e => congrArg d (h 0 e)⟩

open Real Filter Topology

lemma tri (p : Price K S) (a : Fin 3 → S) :
    2 * p.width a ≤ p.d (a 0) (a 1) + p.d (a 1) (a 2) + p.d (a 2) (a 0) := by
  let D := p.d (a 0) (a 1) + p.d (a 1) (a 2) + p.d (a 2) (a 0)
  let w := p.width a
  suffices 2*w - D ≤ 0 by exact sub_nonpos.mp this
  have hL : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hg : Tendsto (fun n : ℕ => (D * log 3) / log n + 4*w / √(log n)) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := D * log 3)).div_atTop hL).add
      ((tendsto_const_nhds (x := 4*w)).div_atTop (tendsto_sqrt_atTop.comp hL))
  refine ge_of_tendsto hg ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : 0 < n := by omega
  obtain ⟨s, hs, card, free⟩ := rothNumberNat_spec n
  have large : (n : ℝ) * exp (-4 * √(log n)) ≤ s.card := card ▸ Behrend.roth_lower_bound
  have spos : 0 < (s.card : ℝ) := lt_of_lt_of_le (by positivity) large
  have logS := log_le_log (by positivity) large
  have : NeZero n := ⟨hn'.ne'⟩
  have : Nonempty (s : Type) := (Finset.card_pos.mp (by exact_mod_cast spos)).to_subtype
  have h : w * bits (Fin n × s) ≤ D * bits (Fin (3*n)) := by
    rw [show w = p.width a from rfl, ← Price.label]
    refine (p.res (Triple.pull hs free a)).trans ((p.mul_le ..).trans
      ((add_le_add (p.mul_le ..) le_rfl).trans ?_))
    rw [Price.edge, Price.edge, Price.edge, ← add_mul, ← add_mul]
  simp only [bits_eq, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
    Nat.cast_mul, Nat.cast_ofNat, Real.logb, ← mul_div_assoc] at h
  rw [div_le_div_iff_of_pos_right (log_pos (by norm_num)),
    log_mul (by positivity) spos.ne', log_mul (by norm_num) (by positivity)] at h
  rw [log_mul (by positivity) (by positivity), log_exp] at logS
  have t : 0 < log n := log_pos (by exact_mod_cast hn)
  rw [show 4*w/√(log n) = (4*w*√(log n))/log n by
    rw [div_eq_div_iff (by positivity) t.ne', mul_assoc (4*w), ← sq, sq_sqrt t.le],
    ← add_div, le_div_iff₀ t]
  linarith only [h, mul_le_mul_of_nonneg_left logS (show 0 ≤ w from p.width_nonneg _)]

end Triple

theorem TriangleWidthLaw.of_prerequisites : TriangleWidthLaw := by
  intro K S _ p a
  obtain ⟨E,_,σ,_,_,q,g⟩ := p.big
  unfold Rates.width Rates.d
  rw [← g.width, ← g.d, ← g.d, ← g.d]
  exact Triple.tri q a

end ErhDzBsd.NumberTheory.Transcendence.TensorRate

/-! ### OAI.NumberTheory.Transcendence.TensorRate.TriangleWidthLawProofs -/
public section

theorem ErhDzBsd.NumberTheory.Transcendence.TensorRate.TriangleWidthLaw.holds :
    ErhDzBsd.NumberTheory.Transcendence.TensorRate.TriangleWidthLaw :=
  @ErhDzBsd.NumberTheory.Transcendence.TensorRate.TriangleWidthLaw.of_prerequisites

/-! ### OAI.NumberTheory.Transcendence.TensorRate.ProfileSpanProofs -/
public section

theorem ErhDzBsd.NumberTheory.Transcendence.TensorRate.FlatLaw.holds :
    ErhDzBsd.NumberTheory.Transcendence.TensorRate.FlatLaw :=
  @ErhDzBsd.NumberTheory.Transcendence.TensorRate.FlatLaw.of_prerequisites
    (@ErhDzBsd.NumberTheory.Transcendence.TensorRate.LabelCopyBound.holds)
    (@ErhDzBsd.NumberTheory.Transcendence.TensorRate.JointConvexity.holds)
    (@ErhDzBsd.NumberTheory.Transcendence.TensorRate.TriangleWidthLaw.holds)

theorem ErhDzBsd.NumberTheory.Transcendence.TensorRate.ExactProfile.holds :
    ErhDzBsd.NumberTheory.Transcendence.TensorRate.ExactProfile :=
  @ErhDzBsd.NumberTheory.Transcendence.TensorRate.ExactProfile.of_prerequisites
    (@ErhDzBsd.NumberTheory.Transcendence.TensorRate.WidthScale.holds)
    (@ErhDzBsd.NumberTheory.Transcendence.TensorRate.Placements.holds)
    (@ErhDzBsd.NumberTheory.Transcendence.TensorRate.FlatLaw.holds)

theorem ErhDzBsd.NumberTheory.Transcendence.TensorRate.ProfileSpan.holds :
    ErhDzBsd.NumberTheory.Transcendence.TensorRate.ProfileSpan :=
  @ErhDzBsd.NumberTheory.Transcendence.TensorRate.ProfileSpan.of_prerequisites
    (@ErhDzBsd.NumberTheory.Transcendence.TensorRate.WidthScale.holds)
    (@ErhDzBsd.NumberTheory.Transcendence.TensorRate.PriceCorrespondence.holds)
    (@ErhDzBsd.NumberTheory.Transcendence.TensorRate.Placements.holds)
    (@ErhDzBsd.NumberTheory.Transcendence.TensorRate.Recession.holds)
    (@ErhDzBsd.NumberTheory.Transcendence.TensorRate.PriceHull.holds)
    (@ErhDzBsd.NumberTheory.Transcendence.TensorRate.ExactProfile.holds)

/-! ### OAI.NumberTheory.HeckeWeil.T.Exact.Convert -/
/-!
# TensorPrice flat homogeneous price as exact price
-/

noncomputable section

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

open ErhDzBsd.NumberTheory.Transcendence Tensor
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis (soft logBot expBot scaleBot)
open scoped Classical

namespace Convert

open Schanuel ErhDzBsd.NumberTheory.Transcendence.TensorRate TensorPrice

variable {E K : Type} [Field K]
variable (p : TensorPrice.Price K E)
variable {X Y : Type} [Finite X] [Finite Y]

/-- Log quote in nats. -/
def v (L : Layout E X) (T : X → K) : WithBot ℝ :=
  logBot (p.ρ (Raw.of L T).obj)

lemma bot {L : Layout E X} {T : X → K} : v p L T = ⊥ ↔ T = 0 := by
  rw [v, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.logBot_eq_bot]
  change _ ↔ (Raw.of L T).val = 0
  rw [← Raw.obj_zero]
  exact ⟨fun h ↦ Classical.byContradiction fun g ↦ (p.pos_ρ g).ne' h, fun e => by rw [e, p.ρ_zero]⟩

lemma v_eq {T : X → K} (hT : T ≠ 0) (L : Layout E X) :
    v p L T = ↑(p (Raw.of L T).obj * Real.log 2) := by
  have ne : (Raw.of L T).obj ≠ 0 := mt Raw.obj_zero.mp hT
  rw [v, p.ρ_of ne, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.logBot, ite_eq_right (by positivity), Real.log_rpow (by norm_num)]

lemma prod (L : Layout E X) (M : Layout E Y) (T U) :
    v p (L.prod M) (tmul T U) = v p L T + v p M U := by
  unfold v
  change logBot (p.ρ ((Raw.of L T).obj * (Raw.of M U).obj)) = _
  rw [p.ρ_mul, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.logBot_mul]

lemma res {L : Layout E X} {M : Layout E Y} {T U} (h : L.Res T M U) :
    v p M U ≤ v p L T :=
  ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.logBot_mono (p.nonneg_ρ _) (p.ρ_res (Obj.res_obj.mpr h))

lemma smul (L : Layout E X) (a : K) (T) :
    v p L (a • T) = (Tariff.cold K).scalar a + v p L T := by
  by_cases ha : a = 0
  · subst a; simp [bot]
  rw [Tariff.cold_scalar ha, zero_add]
  have g (b : K) (t) : v p L (b • t) ≤ v p L t := by
    rw [show b • t = (fun x => t x * b) from funext fun _ => mul_comm ..]
    exact res _ (Layout.res_mul t (L.pure_const b))
  exact le_antisymm (g ..) (by simpa [ha] using g a⁻¹ (a • T))

lemma linear {L : Layout E X} {M : Layout E Y} {A : Matrix Y X K} (h : IsLocal L M A) (T) :
    v p M (mv A T) ≤ v p L T + (Tariff.cold K).charge ((Tariff.cold K).op A) := by
  by_cases ha : A = 0
  · simp [ha, (bot p).mpr rfl]
  rw [← Tariff.feeOp, Tariff.cold_feeOp ha, add_zero]
  apply res
  let := Fintype.ofFinite X
  unfold mv
  simpa only [finsum_eq_sum_of_fintype, mul_comm] using Layout.res_pull_contract T
    (show (M.prod L).Local L Prod.snd from fun _ _ _ h => h.2) h

variable [NormedAddCommGroup E]

-- Via wire, as in ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.Price.Movement.
lemma move (hd : p.d = dist) (L : Layout E Y) (a b : E) (T) :
    v p ((Layout.atom b X).prod L) T ≤
      v p ((Layout.atom a X).prod L) T + ↑(dist a b * Real.log (Nat.card X)) := by
  by_cases hX : Nonempty X
  swap
  · have := not_nonempty_iff.mp hX
    rw [(bot p).mpr (Subsingleton.elim T _)]
    exact bot_le
  have nz : wire X K ≠ 0 := by
    let x := Classical.choice hX
    exact fun h => by simpa [wire] using congrFun h (x, x)
  have w : v p (Layout.wire a b X) (wire X K) = ↑(dist a b * Real.log (Nat.card X)) := by
    rw [v_eq p nz]
    change (↑(p (Raw.edge K a b X).obj * Real.log 2) : WithBot ℝ) = _
    rw [p.edge, hd, mul_assoc, bits, Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  rw [← w, ← prod]
  apply res
  let := Fintype.ofFinite X
  let M := ((Layout.atom b X).prod L).prod (Layout.atom a X)
  have hf : M.Local (((Layout.atom a X).prod L).prod (Layout.wire a b X))
      (fun q => ((q.2, q.1.2), (q.2, q.1.1))) :=
    fun _ _ _ h => ⟨⟨h.2, h.1.2⟩, h.2, h.1.1⟩
  simpa [wire] using Layout.res_pull_contract (tmul T (wire X K)) hf (M.pure_const (1 : K))

lemma soft_eq {I : Type} [Fintype I] {w : ℝ} (hw : 0 ≤ w) (y : WithBot ℝ) (x : I → WithBot ℝ)
    (h : SoftEq w (expBot y) (fun i => expBot (x i))) : y = soft w x := by
  rcases hw.eq_or_lt with rfl | hw
  · rw [SoftEq, ite_eq_right (lt_irrefl _)] at h
    rw [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
    apply eq_of_forall_ge_iff
    intro z
    rw [← ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_le_expBot, h]
    simp only [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_nonneg, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_le_expBot, true_and, Finset.sup_le_iff,
      Finset.mem_univ, forall_true_left]
  · rw [SoftEq, ite_eq_left hw] at h
    apply ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_injective (inv_ne_zero hw.ne')
    apply ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_injective
    have e (a : WithBot ℝ) : expBot (scaleBot w⁻¹ a) = expBot a ^ w⁻¹ := by
      cases a with
      | bot => exact (Real.zero_rpow (by positivity)).symm
      | coe a =>
        change Real.exp (w⁻¹ * a) = (Real.exp a) ^ w⁻¹
        rw [← Real.exp_mul, mul_comm]
    simpa only [ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_soft hw.ne', e] using h

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma flat (hd : p.d = dist) (s : Finset E) :
    p.width (Subtype.val : s → E) = width s := by
  let := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : PriceCorrespondence := PriceCorrespondence.holds
  let q : Rates K E := ⟨_, PriceCorrespondence.rates p⟩
  let f : ↥(Set.univ : Set E) → E := Subtype.val
  let g (x : s) : (Set.univ : Set E) := ⟨x, trivial⟩
  change q.width (f ∘ g) = _
  rw [FlatLaw.holds q Set.univ (convex_univ) f
    (by intro x y; change p.d _ _ = _; rw [hd]; rfl) g]
  rw [show Finset.univ.image (fun x => (g x : E)) = s from by ext; simp [g]]
  exact (width_W s).symm

/-- Convert a flat price to `Price`. -/
def price (hd : p.d = dist) : Price E (Tariff.cold K) where
  val := v p
  val_eq_bot := bot p
  val_tmul := prod p
  val_smul := smul p
  val_mv := linear p
  move := move p hd
  direct := by
    intro X I _ _ s L T hs hL hT
    have := hs.to_subtype
    rw [show (Tariff.cold K).c = 0 by simp, add_zero, ← flat p hd]
    apply soft_eq (p.nonneg _)
    simp_rw [v, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.expBot_logBot (p.nonneg_ρ _)]
    let : PriceCorrespondence := PriceCorrespondence.holds
    exact PriceCorrespondence.direct _ _ _ _ (fun x hx => ⟨⟨x, hL hx⟩, rfl⟩)
      fun i _ _ _ _ hx hy e => hT _ i.2 _ _ _ _ e hx hy

omit [FiniteDimensional ℝ E] in
lemma subadd (hd : p.d = dist) (hp : Cube.FlatGrid.Homog p)
    {I : Type} (f g : I → E) (x) :
    p (Obj.map (f + g) x) ≤ p (Obj.map f x) + p (Obj.map g x) := by
  let t : ℝ := 1 / 2
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num [t]
  let h := (t • ·) ∘ (f + g)
  have k (i : I) : h i = AffineMap.lineMap (f i) (g i) t := by
    rw [AffineMap.lineMap_apply_module, show 1 - t = t by norm_num [t], ← smul_add]
    rfl
  let : PriceHull := PriceHull.holds
  have j := PriceHull.joint p x f g h t ht
    (by intro i; rw [hd, k, dist_left_lineMap, Real.norm_of_nonneg ht.1])
    (by intro i; rw [hd, k, dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)])
  unfold h at j
  rw [← Obj.map_map, show p (Obj.map (t • ·) _) = _ from hp _ ht.1 _] at j
  unfold t at j
  linarith only [j]

/-- Convert a homogeneous flat price to `ExactPrice`. -/
def exactPrice (hd : p.d = dist) (hp : Cube.FlatGrid.Homog p) :
    ExactPrice E K where
  toPrice := price p hd
  hom L T r hr := by
    change v p _ _ = scaleBot r (v p L T)
    by_cases h : T = 0
    · simp [h, (bot p).mpr rfl]
    rw [v_eq _ h, v_eq _ h, ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe,
      show p (Raw.of (L.map (r • ·)) T).obj = r * p (Raw.of L T).obj
        from hp r hr.le (Raw.of L T).obj, mul_assoc]
  transl L T e := by
    change v p _ _ = v p L T
    by_cases h : T = 0
    · simp [h, (bot p).mpr rfl]
    let x := (Raw.of L T).obj
    have le (f : E → E) (c : E) : p (Obj.map (fun a => f a + c) x) ≤ p (Obj.map f x) := by
      simpa only [p.colocate, add_zero] using! subadd p hd hp f (fun _ => c) x
    rw [v_eq _ h, v_eq _ h]
    congr 2
    change p (Obj.map (· + e) x) = p x
    apply le_antisymm
    · simpa only [Obj.map_id] using! le id e
    · have b := le (· + e) (-e)
      rwa [show (fun a => a + e + -e) = id by funext; simp, Obj.map_id] at b

lemma real (hd : p.d = dist) (hp : Cube.FlatGrid.Homog p) (L : Layout E X) (T : X → K) :
    (exactPrice p hd hp).real L T = p (Raw.of L T).obj * Real.log 2 := by
  change (v p L T).unbotD 0 = _
  by_cases h : T = 0
  · rw [(bot p).mpr h, WithBot.unbotD_bot, Raw.obj_zero.mpr h, p.zero, zero_mul]
  rw [v_eq _ h, WithBot.unbotD_coe]

end Convert

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T

/-! ### OAI.NumberTheory.HeckeWeil.T.Coffer.Places -/
noncomputable section
namespace ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

open Arith NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

lemma product_ineq (s : Finset (Place K)) (hs : ∀ σ, Place.inf σ ∈ s)
    (x : K) (hx : IsIntegral ℤ x) :
    0 ≤ ∑ v ∈ s, v.weight * Real.log (v.abv x) := by
  by_cases h : x = 0
  · simp [h]
  let f (v : Place K) := v.weight * Real.log (v.abv x)
  have hf : Function.HasFiniteSupport f := by
    refine (Place.hasFiniteMulSupport h).subset ?_
    exact fun v hv (e : v.abv x = 1) => hv (by simp [f, e])
  rw [← Place.product_formula x]
  apply le_trans (finsum_eq_sum_of_support_subset (f := f)
    (s := s ∪ hf.toFinset) (by
      intro v hv
      exact Finset.mem_union_right _ (hf.mem_toFinset.mpr hv))).le
  change (∑ v ∈ _, f v) ≤ ∑ v ∈ s, f v
  rw [← neg_le_neg_iff, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
  rintro (_ | v) _ hv
  · exact (hv (hs _)).elim
  · exact neg_nonneg.mpr <| mul_nonpos_of_nonneg_of_nonpos (Place.weight_pos _).le
      (Real.log_nonpos (v.abv.nonneg _) (v.abv_le_one ⟨x, hx⟩))

/-- Ambient finite set of places (ports) — instanced locally during a proof. -/
class Ports (K : Type) [Field K] [NumberField K] where
  tests : Finset (Place K)
  arch : ∀ σ, Place.inf σ ∈ tests

variable [Ports K]

/-- Current set of places. -/
def ports (K : Type) [Field K] [NumberField K] [Ports K] : Finset (Place K) :=
  Ports.tests (K := K)

lemma mem_ports (σ : InfinitePlace K) : Place.inf σ ∈ ports K :=
  Ports.arch σ

variable (K)

/-- Its nonarchimedean places. -/
abbrev FinPorts := {v : FinPlace K // Place.fin v ∈ ports K}

instance : Fintype (FinPorts K) :=
  ((ports K).finite_toSet.preimage Place.fin_injective.injOn).fintype

/-- The ports presented as finite and infinite. -/
abbrev Till := FinPorts K ⊕ InfinitePlace K

variable {K}

/-- Sum to finite-set indexing. -/
def listed : Till K ≃ ↥(ports K) where
  toFun
    | .inl v => ⟨_, v.property⟩
    | .inr σ => ⟨_, mem_ports σ⟩
  invFun
    | ⟨.fin v, hv⟩ => .inl ⟨v, hv⟩
    | ⟨.inf σ, _⟩ => .inr σ
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro ⟨(_ | _), _⟩ <;> rfl

/-- Product formula weight. -/
def toll (t : Till K) : ℝ := (listed t).val.weight

lemma toll_pos (t : Till K) : 0 < toll t := Place.weight_pos _

lemma total_pos : 0 < ∑ t : Till K, toll t :=
  Finset.sum_pos (fun _ _ => toll_pos _) Finset.univ_nonempty

/-- Weighted mean. -/
def tax (u : Till K → ℝ) : ℝ := (∑ t, toll t * u t) / ∑ t : Till K, toll t

theorem tax_const (x : ℝ) : tax (K := K) (fun _ => x) = x := by
  rw [tax, ← Finset.sum_mul, mul_comm, mul_div_cancel_right₀ x total_pos.ne']

theorem tax_add (u v : Till K → ℝ) :
    tax (fun t => u t + v t) = tax u + tax v := by
  simp only [tax, mul_add, Finset.sum_add_distrib, add_div]

theorem tax_scale (c : ℝ) (u : Till K → ℝ) :
    tax (fun t => c * u t) = c * tax u := by
  simp only [tax, mul_left_comm _ c, ← Finset.mul_sum, mul_div_assoc]

theorem tax_neg_iff (u : Till K → ℝ) :
    tax u < 0 ↔ ∑ t, toll t * u t < 0 := by
  rw [tax, div_lt_iff₀ total_pos, zero_mul]

/-- Size bound at finite place. -/
def Small (v : FinPorts K) (a : ℝ) (x : K) : Prop :=
  v.val.abv x ≤ (2 : ℝ) ^ a

lemma exit_zero (u : Till K → ℝ) (x : K) (hi : IsIntegral ℤ x)
    (hu : tax u < 0)
    (ha : ∀ σ : InfinitePlace K, ‖σ.embedding x‖ ≤ (2 : ℝ) ^ (u (.inr σ)))
    (hd : ∀ v : FinPorts K, Small v (u (.inl v)) x) : x = 0 := by
  by_contra hx
  have h := product_ineq (ports K) mem_ports x hi
  have neg := mul_neg_of_neg_of_pos ((tax_neg_iff u).mp hu)
    (Real.log_pos (show (1 : ℝ) < 2 by norm_num))
  rw [← Finset.sum_attach] at h
  rw [Finset.attach_eq_univ, ← listed.sum_comp] at h
  apply neg.not_ge
  rw [Finset.sum_mul]
  apply h.trans
  apply Finset.sum_le_sum
  intro t _
  rw [mul_assoc, ← Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (Place.weight_pos _).le
  apply Real.log_le_log ((listed t).val.abv.pos hx)
  rcases t with v | σ
  · exact hd v
  · rw [show (listed (.inr σ)).val.abv x = σ x from rfl, ← σ.norm_embedding_eq]
    exact ha σ

end ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

/-! ### OAI.NumberTheory.HeckeWeil.T.Coffer.Local -/
/-!
# Column bounds
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid
open Tensor

variable {K : Type} [Field K] [NumberField K] [Ports K]

namespace Small
variable {t : FinPorts K} {x y : K} {a b : ℝ}

lemma mono (hx : Small t a x) (h : a ≤ b) : Small t b x :=
  le_trans hx (two_mono h)

lemma zero : Small t a (0 : K) := by
  rw [Small, map_zero]; positivity

lemma of_int (h : IsIntegral ℤ x) : Small t 0 x := by
  rw [Small, Real.rpow_zero]
  exact t.val.abv_le_one ⟨x, h⟩

lemma neg (hx : Small t a x) : Small t a (-x) := by
  simpa [Small] using hx

lemma mul (hx : Small t a x) (hy : Small t b y) : Small t (a + b) (x * y) := by
  rw [Small, map_mul, two_add]
  exact mul_le_mul hx hy (t.val.abv.nonneg _) (by positivity)

lemma add (hx : Small t a x) (hy : Small t a y) : Small t a (x + y) :=
  (t.val.isNonarchimedean ..).trans (max_le hx hy)

lemma sum {I : Type*} (s : Finset I) (f : I → K) (h : ∀ i ∈ s, Small t a (f i)) :
    Small t a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

end Small

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Log-Frobenius (or nonarch size) bound. -/
def Fits (t : Till K) (v : X → K) (a : ℝ) : Prop :=
  match t with
  | .inl t => ∀ x, Small t a (v x)
  | .inr σ => ∑ x, ‖σ.embedding (v x)‖ ^ 2 ≤ ((2 : ℝ) ^ a) ^ 2

namespace Fits

variable {t : Till K} {σ : NumberField.InfinitePlace K} {a b : ℝ} {v w : X → K}

theorem zero : Fits t (0 : X → K) a := by
  cases t with
  | inl => exact fun x => Small.zero
  | inr => simp [Fits, sq_nonneg]

theorem neg (h : Fits t v a) : Fits t (-v) a := by
  cases t with
  | inl => exact fun x => (h x).neg
  | inr => simpa [Fits] using h

theorem mono (h : Fits t v a) (e : a ≤ b) : Fits t v b := by
  cases t with
  | inl => exact fun x => (h x).mono e
  | inr =>
    simp only [Fits] at h ⊢
    exact h.trans (pow_le_pow_left₀ (by positivity) (two_mono e) _)

theorem comap (h : Fits t v a) (e : Y ≃ X) : Fits t (v ∘ e) a := by
  cases t with
  | inl => exact fun x => h _
  | inr =>
    simp only [Fits, Function.comp_apply] at h ⊢
    simpa only [← e.sum_comp] using h

theorem entry (h : Fits (.inr σ) v a) (x) :
    ‖σ.embedding (v x)‖ ≤ (2 : ℝ) ^ a :=
  le_of_sq_le_sq ((Finset.single_le_sum
    (f := fun y => ‖σ.embedding (v y)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans
      (show (∑ y, ‖σ.embedding (v y)‖ ^ 2) ≤ ((2 : ℝ) ^ a) ^ 2 from h))
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)

theorem prod {u : Y → K} (h : Fits t v a) (k : Fits t u b) :
    Fits t (tmul v u) (a + b) := by
  cases t with
  | inl => exact fun _ => (h _).mul (k _)
  | inr =>
    simp only [Fits] at h k ⊢
    simp_rw [Fintype.sum_prod_type, tmul_apply, map_mul, norm_mul, mul_pow,
      ← Finset.mul_sum, ← Finset.sum_mul]
    rw [two_add, mul_pow]
    exact mul_le_mul h k (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem add (h : Fits t v a) (k : Fits t w a) :
    Fits t (v + w) (a + 1) := by
  cases t with
  | inl => exact fun x => ((h x).add (k x)).mono (by linarith)
  | inr σ =>
    simp only [Fits, Pi.add_apply, map_add] at h k ⊢
    have p (z u : ℂ) : ‖z + u‖ ^ 2 ≤ 2 * (‖z‖ ^ 2 + ‖u‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) _).trans
        (by nlinarith only [sq_nonneg (‖z‖ - ‖u‖)])
    refine (Finset.sum_le_sum fun _ _ => p ..).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, two_add, Real.rpow_one]
    linarith only [h, k]

end Fits

theorem solid_fits {v : X → K} (h : IntegralEntries v) :
    ∃ a : ℝ, ∀ t, Fits t v a := by
  obtain ⟨c, hc⟩ :=
    (Set.finite_range (fun σ : NumberField.InfinitePlace K =>
      ∑ x, ‖σ.embedding (v x)‖ ^ 2)).bddAbove
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, ?_⟩
  rintro (_ | σ)
  · exact fun x => (Small.of_int (h x)).mono (by positivity)
  · simp only [Fits, Real.rpow_natCast]
    refine (hc (Set.mem_range_self σ)).trans (hn.le.trans ?_)
    rw [sq]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

theorem Fits.unit [Unique X] (t : Till K) : Fits t (fun _ : X => 1) 0 := by
  cases t with
  | inl => exact fun _ => Small.of_int isIntegral_one
  | inr => simp [Fits]

theorem Fits.pow {t : Till K} {v : X → K} {a}
    (h : Fits t v a) (n : ℕ) :
    Fits t (tpow v n) (n * a) := by
  induction n with
  | zero =>
    rw [show tpow v 0 = (fun _ => 1) by funext; simp, Nat.cast_zero, zero_mul]
    exact unit t
  | succ n ih =>
    let e := (Fin.consEquiv (fun _ : Fin (n + 1) => X)).symm
    have eq : tpow v (n + 1) = tmul v (tpow v n) ∘ e := by
      funext x
      exact Fin.prod_univ_succ _
    rw [eq, Nat.cast_succ, add_mul, one_mul, add_comm _ a]
    exact (h.prod ih).comap e

end ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

/-! ### OAI.NumberTheory.HeckeWeil.T.Coffer.Vault -/
noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

open Tensor TensorPrice
open scoped Classical

variable {K S X Y : Type} [Field K] [NumberField K] [Ports K] [Fintype X] [Fintype Y]

/-- Payout eligibility (on a tensor and an integer weight). -/
abbrev Accept (K S : Type) [Field K] := Obj K S → ℤ → Prop

/-- Vault with tax mass `a`, overhead `b`, payout eligibility `W`. -/
def Vault (L : Layout S X) (v : X → K) (a b : ℝ) (W : Accept K S) : Prop :=
  IntegralEntries v ∧ ∃ u : Till K → ℝ, tax u ≤ a ∧
  ∀ t, ∃ (I : Type) (_ : Fintype I),
    Fintype.card I ≤ (2 : ℝ) ^ b ∧
    ∃ (w : I → X → K) (j : I → ℤ),
      (∀ x, v x = ∑ i, w i x) ∧
      ∀ i, Fits t (w i) (u t + j i) ∧
        ((Raw.of L (w i)).obj ≠ 0 → W (Raw.of L (w i)).obj (j i))

/-- Liquid: spanned by not too many vaults. Allow the vaults extra
mass according to log dimension of the output. -/
def Flow (L : Layout S X) (v : X → K) (a b : ℝ) (W : Accept K S) : Prop :=
  ∃ (I : Type) (_ : Fintype I),
    Fintype.card I ≤ (2 : ℝ) ^ b ∧
    ∃ (c : I → K) (y : I → X → K),
      (∀ x, v x = ∑ i, c i * y i x) ∧
      ∀ i, Vault L (y i) (a + bits X) b W

/-- Liquid, object version. -/
def Liquid (r : Obj K S) (a b : ℝ) (W : Accept K S) : Prop :=
  ∀ ⦃X⦄ [Fintype X] (L : Layout S X) (v : X → K),
    (Raw.of L v).obj = r → Flow L v a b W

variable {L : Layout S X} {M : Layout S Y} {v : X → K} {z : Y → K}
variable {a b a' b' : ℝ} {W W' W'' : Accept K S}

namespace Vault

theorem mono (h : Vault L v a b W) (ea : a ≤ a') (eb : b ≤ b')
    (ew : ∀ r j, W r j → W' r j) : Vault L v a' b' W' := by
  obtain ⟨hv, u, hu, h⟩ := h
  refine ⟨hv, u, hu.trans ea, fun t => ?_⟩
  obtain ⟨I, tI, hi, w, j, e, g⟩ := h t
  exact ⟨I, tI, hi.trans (two_mono eb), w, j, e,
    fun i => ⟨(g i).1, fun h => ew _ _ ((g i).2 h)⟩⟩

theorem trivial (hv : IntegralEntries v) (h : ∀ t, Fits t v a)
    (hw : W (Raw.of L v).obj 0) : Vault L v a 0 W := by
  refine ⟨hv, (fun _ => a), (tax_const a).le, fun t => ?_⟩
  exact ⟨Unit, inferInstance, by simp, (fun _ => v), (fun _ => 0),
    by simp, fun _ => ⟨by simpa using h t, fun _ => hw⟩⟩

theorem prod (hv : Vault L v a b W) (hz : Vault M z a' b' W')
    (hw : ∀ r j s i, W r j → W' s i → r * s ≠ 0 → W'' (r * s) (j + i)) :
    Vault (L.prod M) (tmul v z) (a + a') (b + b') W'' := by
  obtain ⟨hv, u, hu, h⟩ := hv
  obtain ⟨hz, u', hu', h'⟩ := hz
  refine ⟨hv.prod hz, _, (tax_add u u').le.trans (add_le_add hu hu'), fun t => ?_⟩
  obtain ⟨I, tI, hi, w, i, e, g⟩ := h t
  obtain ⟨J, tJ, hj, w', j, e', g'⟩ := h' t
  refine ⟨I × J, inferInstance, ?_,
    (fun p => tmul (w p.1) (w' p.2)), (fun p => i p.1 + j p.2), fun x => ?_,
    fun p => ⟨?_, ?_⟩⟩
  · rw [Fintype.card_prod, Nat.cast_mul, two_add]
    exact mul_le_mul hi hj (by positivity) (by positivity)
  · rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
    simp [Finset.mul_sum]
  · dsimp only
    rw [Int.cast_add, add_add_add_comm]
    exact (g _).1.prod (g' _).1
  · let x := (Raw.of L (w p.1)).obj
    let y := (Raw.of M (w' p.2)).obj
    intro hn
    change x * y ≠ 0 at hn
    exact hw x _ y _ ((g _).2 (left_ne_zero_of_mul hn)) ((g' _).2 (right_ne_zero_of_mul hn)) hn

theorem comap (h : Vault L v a b W) (e : Y ≃ X) (he : M.Local L e) :
    Vault M (v ∘ e) a b W := by
  obtain ⟨hv, u, hu, h⟩ := h
  refine ⟨fun y => hv _, u, hu, fun t => ?_⟩
  obtain ⟨I, tI, hi, w, i, f, g⟩ := h t
  refine ⟨I, tI, hi, (fun k => w k ∘ e), i, fun y => f _, fun k => ⟨(g k).1.comap e, ?_⟩⟩
  have eq : (Raw.of M (w k ∘ e)).obj = (Raw.of L (w k)).obj :=
    Raw.obj_eq.mpr (.inl ⟨e, he, fun _ => rfl⟩)
  simpa only [eq] using (g k).2

end Vault

namespace Flow

theorem zero : Flow L (0 : X → K) a b W :=
  ⟨Empty, inferInstance, by simpa using Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) b,
    Empty.elim, Empty.elim,
    by simp, fun i => i.elim⟩

theorem mono (h : Flow L v a b W) (ea : a ≤ a') (eb : b ≤ b')
    (ew : ∀ r j, W r j → W' r j) : Flow L v a' b' W' := by
  obtain ⟨I, tI, hi, c, y, e, g⟩ := h
  exact ⟨I, tI, hi.trans (two_mono eb), c, y, e,
    fun i => (g i).mono (by gcongr) eb ew⟩

theorem prod [Nonempty X] [Nonempty Y]
    (hv : Flow L v a b W) (hz : Flow M z a' b' W')
    (hw : ∀ r j s i, W r j → W' s i → r * s ≠ 0 → W'' (r * s) (j + i)) :
    Flow (L.prod M) (tmul v z) (a + a') (b + b') W'' := by
  obtain ⟨I, tI, hi, c, w, e, g⟩ := hv
  obtain ⟨J, tJ, hj, c', w', e', g'⟩ := hz
  refine ⟨I × J, inferInstance, ?_, (fun p => c p.1 * c' p.2),
    (fun p => tmul (w p.1) (w' p.2)), fun x => ?_, fun p => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, two_add]
    exact mul_le_mul hi hj (by positivity) (by positivity)
  · rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
  · rw [bits_prod, add_add_add_comm]
    exact (g _).prod (g' _) hw

theorem comap (h : Flow L v a b W) (e : Y ≃ X) (he : M.Local L e) :
    Flow M (v ∘ e) a b W := by
  obtain ⟨I, tI, hi, c, y, f, g⟩ := h
  refine ⟨I, tI, hi, c, (fun i => y i ∘ e), fun _ => f _, fun i => ?_⟩
  rw [bits_congr e]
  exact (g i).comap e he

theorem liquid (h : Flow L v a b W) :
    Liquid (Raw.of L v).obj a b W := by
  intro Y _ M z eq
  rcases Raw.obj_eq.mp eq with ⟨e, he, hz⟩ | ⟨hz, _⟩
  · rw [show z = v ∘ e from funext hz]
    exact h.comap e he
  · rw [show z = 0 from hz]
    exact zero

end Flow

namespace Liquid

variable {x y : Obj K S}

theorem mono (h : Liquid x a b W) (ea : a ≤ a') (eb : b ≤ b')
    (ew : ∀ r j, W r j → W' r j) : Liquid x a' b' W' :=
  fun ⦃_⦄ _ L v e => (h L v e).mono ea eb ew

theorem zero : Liquid (0 : Obj K S) a b W := by
  intro X _ L v e
  rw [show v = 0 from Raw.obj_zero.mp e]
  exact Flow.zero

theorem one (hw : W 1 0) : Liquid (1 : Obj K S) 0 0 W := by
  apply Flow.liquid (L := (Raw.one K S).lay) (v := (Raw.one K S).val)
  refine ⟨Unit, inferInstance, by simp, (fun _ => 1), (fun _ => (Raw.one K S).val),
    by simp, fun _ => ?_⟩
  rw [bits_subsingleton, add_zero]
  exact Vault.trivial (fun _ => isIntegral_one) (fun _ => Fits.unit _) hw

theorem mul (hx : Liquid x a b W) (hy : Liquid y a' b' W')
    (hw : ∀ r j s i, W r j → W' s i → r * s ≠ 0 → W'' (r * s) (j + i)) :
    Liquid (x * y) (a + a') (b + b') W'' := by
  by_cases e : x * y = 0
  · rw [e]; exact zero
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  have : Nonempty r.X := ⟨(Raw.exists_ne (left_ne_zero_of_mul e)).choose⟩
  have : Nonempty s.X := ⟨(Raw.exists_ne (right_ne_zero_of_mul e)).choose⟩
  exact ((hx r.lay r.val rfl).prod (hy s.lay s.val rfl) hw).liquid

end Liquid

section LocalFinite

open Filter

variable {I : Type*} {V : I → Accept K S} {l : Filter I}

/-- Payout eligibility is only needed for finitely many payouts. -/
theorem Vault.finite_mono (h : Vault L v a b W)
    (ew : ∀ r j, r ≠ 0 → W r j → ∀ᶠ i in l, V i r j) :
    ∀ᶠ i in l, Vault L v a b (V i) := by
  obtain ⟨hv, u, hu, h⟩ := h
  choose J tJ hi w j e g using h
  have eg : ∀ᶠ i in l, ∀ t k,
      (Raw.of L (w t k)).obj ≠ 0 → V i (Raw.of L (w t k)).obj (j t k) := by
    simp only [eventually_all]
    exact fun t k hx => ew _ _ hx ((g t k).2 hx)
  filter_upwards [eg] with i gi
  exact ⟨hv, u, hu, fun t => ⟨J t, tJ t, hi t, w t, j t, e t,
    fun k => ⟨(g t k).1, gi t k⟩⟩⟩

theorem Liquid.finite_mono {x : Obj K S} (h : Liquid x a b W)
    (ew : ∀ r j, r ≠ 0 → W r j → ∀ᶠ i in l, V i r j) :
    ∀ᶠ i in l, Liquid x a b (V i) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨J, tJ, hi, c, y, e, g⟩ := h r.lay r.val rfl
  filter_upwards [eventually_all.mpr fun j => (g j).finite_mono ew] with i gi
  exact Flow.liquid (L := r.lay) (v := r.val) ⟨J, tJ, hi, c, y, e, gi⟩

end LocalFinite

section Exit

variable {c : ℝ} {A : Set (Obj K S)}

/-- From a sufficiently negative-mass vault we can exit with a ticket. -/
theorem Vault.exit (h : Vault L v a b W) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hneg : a + (b + c + bits X) < 0)
    (hw : ∀ r j, W r j → r ≠ 0 → 0 ≤ j → r ∈ A) :
    Tests A c (bits (Till K) + b) L v := by
  obtain ⟨hv, u, hu, h⟩ := h
  choose I tI hi w j e g using h
  let U (t) := Finset.univ.filter fun i =>
    0 ≤ j t i ∧ (Raw.of L (w t i)).obj ≠ 0
  let R (t) := (U t).image (w t)
  refine ⟨Finset.univ.biUnion R, ?_, ?_, ?_⟩
  · rw [two_add, rpow_bits]
    calc
      _ ≤ ∑ t, ((R t).card : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _t : Till K, (2 : ℝ) ^ b := by
        refine Finset.sum_le_sum fun t _ => le_trans ?_ (hi t)
        exact_mod_cast (Finset.card_image_le.trans (U t).card_le_univ)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · intro y hy
    obtain ⟨t, _, hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨_, hj, hne⟩ := Finset.mem_filter.mp hi
    exact hw _ _ ((g t i).2 hne) hne hj
  · intro f hf hz
    have hf' : IntegralEntries f := fun x => (hf x inferInstance).1
    have eq (t) : ∑ x, f x * v x = ∑ i, ∑ x, f x * w t i x := by
      simp_rw [e t, Finset.mul_sum]
      exact Finset.sum_comm
    have hterm (t i) :
        (∑ x, f x * w t i x = 0) ∨ Fits t (w t i) (u t) := by
      rcases lt_or_ge (j t i) 0 with h | h
      · right
        exact (g t i).1.mono (add_le_of_nonpos_right (by exact_mod_cast h.le))
      left
      by_cases hne : (Raw.of L (w t i)).obj = 0
      · rw [show w t i = 0 from Raw.obj_zero.mp hne]
        simp
      exact hz _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h, hne⟩)⟩)
    apply exit_zero (fun t => u t + (b + c + bits X)) _ (solid_dot hf' hv)
    · rw [tax_add, tax_const]
      linarith only [hu, hneg]
    · intro σ
      let t : Till K := .inr σ
      rw [eq t, map_sum]
      calc
        _ ≤ ∑ _i : I t, (2 : ℝ) ^ (bits X) * (2 ^ c * 2 ^ (u t)) := by
          refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
          rcases hterm t i with h | h
          · rw [h, map_zero, norm_zero]
            positivity
          rw [map_sum]
          refine le_trans ?_ (mul_le_mul_of_nonneg_right (card_le_rpow_bits X)
            (by positivity : 0 ≤ (2 : ℝ) ^ c * 2 ^ (u t)))
          rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
          refine (norm_sum_le ..).trans (Finset.sum_le_sum fun x _ => ?_)
          rw [map_mul, norm_mul]
          exact mul_le_mul ((hf x inferInstance).2 σ.embedding) (h.entry x) (by positivity)
            (by positivity)
        _ ≤ (2 : ℝ) ^ b * (2 ^ (bits X) * (2 ^ c * 2 ^ (u t))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hi _) (by positivity)
        _ = _ := by rw [two_add, two_add, two_add]; dsimp [t]; ring
    · intro w
      rw [eq (.inl w)]
      apply Small.sum
      intro i _
      rcases hterm (.inl w) i with h | h
      · rw [h]; exact Small.zero
      refine Small.sum _ _ fun x _ =>
        ((Small.of_int (hf' x)).mul (h x)).mono ?_
      linarith only [hb, hc, bits_nonneg X]

theorem Flow.exit (h : Flow L v a b W) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hneg : a + b + c + 2 * bits X < 0)
    (hw : ∀ r j, W r j → r ≠ 0 → 0 ≤ j → r ∈ A) :
    Tests A c (b + (bits (Till K) + b)) L v := by
  obtain ⟨I, tI, hi, d, y, e, g⟩ := h
  choose R small inA test using
    (fun i => (g i).exit hb hc (by linarith only [hneg]) hw)
  refine ⟨Finset.univ.biUnion R, ?_, ?_, ?_⟩
  · rw [two_add]
    calc
      _ ≤ ∑ i, ((R i).card : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i : I, (2 : ℝ) ^ (bits (Till K) + b) := Finset.sum_le_sum fun i _ => small i
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hi (by positivity)
  · intro z hz
    obtain ⟨i, _, hz⟩ := Finset.mem_biUnion.mp hz
    exact inA i z hz
  · intro f hf hz
    simp_rw [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp_rw [mul_left_comm _ (d i), ← Finset.mul_sum]
    rw [test i f hf _, mul_zero]
    exact fun z h => hz z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)

end Exit

end ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

/-! ### OAI.NumberTheory.HeckeWeil.T.Coffer.Cash -/
/-!
# Cash a restriction

Applying the tinting lemma to the payout terms in the vault for
a power gives liquidity for that power of any restriction (with
only logarithmic losses plus those coming from the original overhead).
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

open Tensor TensorPrice
open scoped Classical

variable {K S X Y : Type} [Field K] [NumberField K] [Ports K] [Fintype X] [Fintype Y]

/-- Overhead for polynomially many terms. -/
def charge (d n : ℕ) : ℝ :=
  d * bits (Fin (n + 1))

theorem charge_nonneg (d n) : 0 ≤ charge d n :=
  mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _)

theorem charge_add (d e n) :
    charge (d + e) n = charge d n + charge e n := by
  rw [charge, charge, charge, Nat.cast_add, add_mul]

theorem two_charge (d n) :
    (2 : ℝ) ^ charge d n = ↑(n + 1 : ℕ) ^ d := by
  rw [charge, mul_comm, Real.rpow_mul_natCast (by norm_num), rpow_bits, Fintype.card_fin]

open Filter in
theorem eventually_charge_le (d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, charge d n ≤ ε * n := by
  filter_upwards [eventually_poly_le d hε] with n hn
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp ((two_charge d n).le.trans hn)

private def act (d : X × Y → ℤ) (v : X → K) (y : Y) : K :=
  ∑ x, v x * d (x, y)

variable {σ : NumberField.InfinitePlace K}

omit [Ports K] [Fintype Y] in
private theorem entry_act (d : X × Y → ℤ) (v : X → K) (z : ℂ) (y) :
    z * σ.embedding (act d v y) = ∑ x, (z * σ.embedding (v x)) * d (x, y) := by
  simp [act, map_sum, map_intCast, mul_assoc, Finset.mul_sum]

private theorem fits_act_fin {w : FinPorts K} (d : X × Y → ℤ) {v : X → K} {a}
    (h : Fits (.inl w) v a) : Fits (.inl w) (act d v) a := by
  intro y
  refine Small.sum _ _ fun x _ => ?_
  simpa only [add_zero] using (h x).mul (Small.of_int (isIntegral_intCast (B := K) (d (x, y))))

private theorem fits_scaled {v : X → K} (a g : ℝ) :
    Fits (.inr σ) v (g + a) ↔
      ∑ x, ‖↑((2 : ℝ) ^ (-a)) * σ.embedding (v x)‖ ^ 2 ≤ ((2 : ℝ) ^ g) ^ 2 := by
  simp only [Fits, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.mul_sum]
  rw [Real.rpow_neg (by norm_num), inv_pow, inv_mul_le_iff₀ (by positivity), two_add,
    mul_pow, mul_comm (((2 : ℝ) ^ g) ^ 2)]

variable {L : Layout S X} {M : Layout S Y} {v : X → K} {z : Y → K}
variable {W : Accept K S}

private theorem liquid_of_tintable {a b c : ℝ}
    (h : Vault L v a b W)
    (stable : ∀ r s j, Obj.Res r s → W r j → s ≠ 0 → W s j)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (tintable :
      ∀ (E : Type) [Fintype E] (f : E → X → ℂ),
        ∃ (B : Type) (_ : Fintype B), Fintype.card B ≤ (2 : ℝ) ^ c ∧
        ∃ (p : B → K) (d : B → X × Y → ℤ),
        (∀ y, z y = ∑ i, p i * act (d i) v y) ∧
        ∀ i, (L.prod M).Pure (d i) ∧
          ∑ e, ∑ y, ‖∑ x, f e x * d i (x, y)‖ ^ 2 ≤
            Fintype.card Y * ∑ e, ∑ x, ‖f e x‖ ^ 2) :
    Liquid (Raw.of M z).obj (a + (bits (NumberField.InfinitePlace K) + b)) (b + c) W := by
  obtain ⟨hv, u, hu, h⟩ := h
  choose I tI hi w j eq g using h
  let E := Σ σ : NumberField.InfinitePlace K, I (.inr σ)
  let wt (e : E) : ℝ := u (.inr e.1) + j (.inr e.1) e.2
  let f (e : E) (x : X) : ℂ :=
    ↑((2 : ℝ) ^ (-wt e)) * e.1.embedding (w (.inr e.1) e.2 x)
  obtain ⟨B, tB, hB, p, d, ez, h⟩ := tintable E f
  let r := bits (NumberField.InfinitePlace K) + b
  let extra := bits Y + r
  have he : 0 ≤ extra := add_nonneg (bits_nonneg _) (add_nonneg (bits_nonneg _) hb)
  have cost : ∑ e, ∑ x, ‖f e x‖ ^ 2 ≤ (2 : ℝ) ^ r := by
    have little (e : E) : ∑ x, ‖f e x‖ ^ 2 ≤ 1 := by
      have a := (fits_scaled (σ := e.1) (wt e) 0 (v := w (.inr e.1) e.2))
      rw [zero_add, Real.rpow_zero, one_pow] at a
      exact a.mp (g _ _).1
    refine (Finset.sum_le_sum fun e _ => little e).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    unfold E r
    rw [Fintype.card_sigma, Nat.cast_sum, two_add, rpow_bits,
      ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun σ _ => hi _
  have cost' : ↑(Fintype.card Y) * ∑ e, ∑ x, ‖f e x‖ ^ 2 ≤ ((2 : ℝ) ^ extra) ^ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ extra := by
        unfold extra
        rw [two_add]
        exact mul_le_mul_of_nonneg (card_le_rpow_bits Y) cost (by positivity) (by positivity)
      _ ≤ _ := by
        rw [sq]
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) he)
  apply Flow.liquid
  refine ⟨B, tB, hB.trans (two_mono (le_add_of_nonneg_left hb)), p,
    (fun i => act (d i) v), ez, fun i => ?_⟩
  refine ⟨fun y => IsIntegral.sum _ (fun x _ => (hv x).mul (isIntegral_intCast _)),
    (fun t => extra + u t), ?_, fun t => ?_⟩
  · rw [tax_add, tax_const]
    unfold extra r
    linarith only [hu]
  refine ⟨I t, tI t, (hi t).trans (two_mono (le_add_of_nonneg_right hc)),
    (fun k => act (d i) (w t k)), j t, fun y => ?_, fun k => ⟨?_, fun hn => ?_⟩⟩
  · unfold act
    simp_rw [eq t, Finset.sum_mul]
    exact Finset.sum_comm
  · rw [add_assoc]
    cases t with
    | inl => exact (fits_act_fin _ (g _ k).1).mono (le_add_of_nonneg_left he)
    | inr σ =>
      rw [fits_scaled]
      simp_rw [entry_act]
      refine le_trans ?_ ((h i).2.trans cost')
      have e (x) : ↑((2 : ℝ) ^ (-(u (.inr σ) + j (.inr σ) k))) *
          σ.embedding (w (.inr σ) k x) = f ⟨σ, k⟩ x := rfl
      simp_rw [e]
      exact Finset.single_le_sum (f := fun e =>
        ∑ y, ‖∑ x, f e x * d i (x, y)‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ (⟨σ, k⟩ : E))
  · have rel : Obj.Res (Raw.of L (w t k)).obj
        (Raw.of M (act (d i) (w t k))).obj :=
      Obj.res_obj.mpr ((Layout.res_iff L M _ _).mpr
        ⟨_, (h i).1.hom (Int.castRingHom K), fun _ => rfl⟩)
    exact stable _ _ _ rel ((g t k).2 (rel.ne hn)) hn

private theorem liquid_power [Fintype S] [Nonempty X]
    (res : L.Res v M z) :
    ∃ d, ∀ (n : ℕ) (a b : ℝ) (W : Accept K S),
      0 ≤ b →
      (∀ r s j, Obj.Res r s → W r j → s ≠ 0 → W s j) →
      Vault (L.pow n) (tpow v n) a b W →
      Liquid ((Raw.of M z).obj ^ n)
        (a + (bits (NumberField.InfinitePlace K) + b)) (b + charge d n) W := by
  obtain ⟨m, hm, hz⟩ := (Layout.res_iff _ _ _ _).mp res
  refine ⟨Fintype.card (X × Y) + Fintype.card X * Fintype.card S,
    fun n a b W hb stable h => ?_⟩
  rw [← Raw.power_obj]
  refine liquid_of_tintable (M := M.pow n) (z := tpow z n) h stable hb (charge_nonneg ..) ?_
  intro E tE f
  obtain ⟨B, tB, hB, p, d, e, pure⟩ := benign_power hm n f
  refine ⟨B, tB, by rw [two_charge]; exact_mod_cast hB, p, d, fun y => ?_, pure⟩
  rw [tpow_apply]
  simp_rw [hz, Fintype.prod_sum, Finset.prod_mul_distrib, e, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold act
  simp_rw [Finset.mul_sum, tpow_apply]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_left_comm ..

/-! ### Bonds and their liquidity -/

universe u

/-- Prices on the working site set, with slopes. -/
structure Policy (K S : Type) [Field K] (I : Type u) where
  price : I → Price K S
  slope : I → ℝ
  nonneg : ∀ i, 0 ≤ slope i

variable {I : Type u}

/-- Price cut: allowable given a bill at each price. -/
def Policy.within (P : Policy K S I) (b : I → ℝ) : Accept K S :=
  fun x j => ∀ i, P.price i x + P.slope i * j ≤ b i

/-- A bond: if nonzero, comes by restriction from a tensor with vaults
for its powers, at mass per copy `a`, logarithmic overhead and bill
per copy `b`. -/
def Bond (P : Policy K S I) (x : Obj K S) (a : ℝ) (b : I → ℝ) : Prop :=
  x ≠ 0 →
  ∃ (X : Type) (_ : Fintype X) (L : Layout S X) (v : X → K),
    Obj.Res (Raw.of L v).obj x ∧
    ∃ d, ∀ n : ℕ, Vault (L.pow n) (tpow v n) (n * a) (charge d n)
      (P.within (fun i => n * b i))

namespace Bond

variable {P : Policy K S I} {x y : Obj K S} {a a' : ℝ} {b b' : I → ℝ}

lemma zero : Bond P (0 : Obj K S) a b := fun h => (h rfl).elim

lemma mono (h : Bond P x a b) (ha : a ≤ a') (hb : ∀ i, b i ≤ b' i) :
    Bond P x a' b' := by
  intro hx
  obtain ⟨X, tX, L, v, rel, d, g⟩ := h hx
  exact ⟨X, tX, L, v, rel, d, fun n => (g n).mono
    (by gcongr) le_rfl (fun _ _ h i => (h i).trans
      (mul_le_mul_of_nonneg_left (hb _) (Nat.cast_nonneg _)))⟩

lemma res (h : Bond P x a b) (rel : x.Res y) :
    Bond P y a b := by
  intro hy
  obtain ⟨X, tX, L, v, r, g⟩ := h (rel.ne hy)
  exact ⟨X, tX, L, v, r.trans rel, g⟩

private theorem via_obj {α β}
    (eq : (Raw.of L v).obj = (Raw.of M z).obj)
    (ne : (Raw.of L v).obj ≠ 0)
    (h : Vault M z α β W) : Vault L v α β W := by
  obtain ⟨e, he, eq⟩ := Raw.iso_of eq ne
  rw [show v = z ∘ e from funext eq]
  exact h.comap e he

lemma mul (hx : Bond P x a b) (hy : Bond P y a' b') :
    Bond P (x * y) (a + a') (fun i => b i + b' i) := by
  intro hn
  obtain ⟨X, tX, L, v, r, c, g⟩ := hx (left_ne_zero_of_mul hn)
  obtain ⟨Y, tY, M, z, s, d, h⟩ := hy (right_ne_zero_of_mul hn)
  refine ⟨X × Y, inferInstance, L.prod M, tmul v z, r.mul s, c + d, fun n => ?_⟩
  rw [charge_add, mul_add]
  refine via_obj ?_ ?_ ((g n).prod (h n) ?_)
  · change ((((Raw.of L v).prod (Raw.of M z)).power n)).obj =
      ((Raw.of L v).power n).obj * ((Raw.of M z).power n).obj
    rw [Raw.power_obj, Raw.power_obj, Raw.power_obj, Raw.prod_obj, mul_pow]
  · change ((((Raw.of L v).prod (Raw.of M z)).power n)).obj ≠ 0
    rw [Raw.power_obj, Raw.prod_obj]
    exact pow_ne_zero _ ((r.mul s).ne hn)
  · intro x j y k hx hy _ i
    rw [Int.cast_add]
    linarith only [hx i, hy i, (P.price i).mul_le x y]

lemma of_fits (hv : IntegralEntries v) (g : ∀ t, Fits t v a) :
    Bond P (Raw.of L v).obj a (fun i => P.price i (Raw.of L v).obj) := by
  intro _
  refine ⟨X, inferInstance, L, v, .refl _, 0, fun n => ?_⟩
  rw [charge, Nat.cast_zero, zero_mul]
  refine Vault.trivial (hv.pow _) (fun t => (g t).pow _) ?_
  intro i
  rw [Int.cast_zero, mul_zero, add_zero]
  change P.price i ((Raw.of L v).power n).obj ≤ _
  rw [Raw.power_obj, (P.price i).pow]

lemma one : Bond P (1 : Obj K S) 0 (fun _ => 0) := by
  refine (of_fits (L := (Raw.one K S).lay) (v := (Raw.one K S).val)
    (fun _ => isIntegral_one) (fun _ => Fits.unit _)).mono le_rfl fun i => ?_
  exact (P.price i).one.le

lemma prod {J : Type*} (t : Finset J) (x : J → Obj K S) (a : J → ℝ) (b : J → I → ℝ)
    (h : ∀ j ∈ t, Bond P (x j) (a j) (b j)) :
    Bond P (∏ j ∈ t, x j) (∑ j ∈ t, a j) (fun i => ∑ j ∈ t, b j i) := by
  induction t using Finset.induction_on with
  | empty => simpa using (one (P := P))
  | insert j t hj ih =>
    simp only [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).mul
      (ih fun _ hk => h _ (Finset.mem_insert_of_mem hk))

lemma pow (h : Bond P x a b) (n : ℕ) :
    Bond P (x ^ n) (n * a) (fun i => n * b i) := by
  induction n with
  | zero => simpa using (one (P := P))
  | succ n ih =>
    simp only [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

/-- Crude bound on a fixed object after arbitrary site relabeling. -/
theorem crude (x : Obj K S) :
    ∃ a, ∀ {T : Type} {J : Type u} (P : Policy K T J) (f : S → T),
      Bond P (Obj.map f x) a (fun i => P.price i (Obj.map f x)) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨z, hz, h⟩ := clear r.val
  obtain ⟨a, ha⟩ := solid_fits h
  refine ⟨a, fun {T J} P f => ?_⟩
  let L := r.lay.map f
  let x := (Raw.of L r.val).obj
  let y := (Raw.of L (z • r.val)).obj
  have rel : x.Res y := by
    apply Obj.res_obj.mpr
    rw [show z • r.val = (fun i => r.val i * z) from funext fun _ => mul_comm ..]
    exact Layout.res_mul _ (L.pure_const _)
  have inv : y.Res x := by
    apply Obj.res_obj.mpr
    change L.Res (z • r.val) L r.val
    have eq : (fun i => (z • r.val) i * z⁻¹) = r.val := funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, mul_right_comm, mul_inv_cancel₀ hz, one_mul]
    simpa only [eq] using Layout.res_mul (z • r.val) (L.pure_const z⁻¹)
  exact (((of_fits (L := L) h ha).res inv).mono le_rfl fun i => (P.price i).res rel)

private theorem liquidity_core [Fintype S] (h : Bond P x a b) (hx : x ≠ 0) :
    ∃ d, ∀ n : ℕ,
      let e := bits (NumberField.InfinitePlace K) + charge d n
      Liquid (x ^ n) (n * a + e) e (P.within (fun i => n * b i)) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨X, tX, L, v, rel, c, g⟩ := h hx
  have : Nonempty X := ⟨(Raw.exists_ne (rel.ne hx)).choose⟩
  obtain ⟨d, p⟩ := liquid_power (Obj.res_obj.mp rel)
  refine ⟨c + d, fun n => ?_⟩
  dsimp only
  rw [charge_add]
  have transfer : ∀ r s j, Obj.Res r s → P.within (fun i => n * b i) r j →
      s ≠ 0 → P.within (fun i => n * b i) s j :=
    fun _ _ _ rs hr _ i => (add_le_add_left ((P.price i).res rs) _).trans (hr i)
  refine (p n _ _ _ (charge_nonneg ..) transfer (g n)).mono
    ?_ (le_add_of_nonneg_left (bits_nonneg _)) (fun _ _ => id)
  linarith only [charge_nonneg d n]

lemma liquid [Finite S] (h : Bond P x a b) :
    ∃ e, Liquid x (a + e) e (P.within b) := by
  by_cases hx : x = 0
  · rw [hx]
    exact ⟨0, Liquid.zero⟩
  let := Fintype.ofFinite S
  obtain ⟨d, g⟩ := h.liquidity_core hx
  exact ⟨bits (NumberField.InfinitePlace K) + charge d 1, by simpa using g 1⟩

open Filter in
lemma liquid_pow [Finite S] (h : Bond P x a b) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧
      Liquid (x ^ n) (n * a + ε * n) (ε * n) (P.within (fun i => n * b i)) := by
  by_cases hx : x = 0
  · exact ⟨1, by decide, by rw [hx, pow_one]; exact Liquid.zero⟩
  let := Fintype.ofFinite S
  obtain ⟨d, g⟩ := h.liquidity_core hx
  have big := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (bits (NumberField.InfinitePlace K) / (ε / 2)))
  obtain ⟨n, np, hn, cn⟩ := ((eventually_gt_atTop 0).and
    (big.and (eventually_charge_le d (half_pos he)))).exists
  have le : bits (NumberField.InfinitePlace K) + charge d n ≤ ε * n := by
    linarith only [(div_le_iff₀ (half_pos he)).mp hn, cn]
  exact ⟨n, np, (g n).mono (by gcongr) le (fun _ _ => id)⟩

end Bond

end ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

/-! ### OAI.NumberTheory.HeckeWeil.T.Coffer.Stripe -/
/-!
# Tile expansion

A bond criterion by splitting per column with two weights.
Products give an expansion indexed by words for each power; we
compress by their histograms, as in `Tensor/Price/Sums` (compare
also `splitPower` usage in `Tensor/Flat/Laws`).
Price width and one bit of column bound per factor pay for the
summation along each fiber; weights are consistent by histogram.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

open Tensor TensorPrice
open scoped Classical

variable {K S X Y : Type} [Field K] [Fintype X] [Fintype Y]

section
variable [NumberField K] [Ports K] {t : Till K}

lemma Fits.sum {v : Y → X → K} {a : ℝ}
    (h : ∀ y, Fits t (v y) a) :
    Fits t (∑ y, v y) (a + bits Y) := by
  cases t with
  | inl =>
    intro x
    rw [Finset.sum_apply]
    exact (Small.sum _ _ (fun y _ => h y x)).mono
      (le_add_of_nonneg_right (bits_nonneg _))
  | inr σ =>
    have entry (x : X) :
        ‖σ.embedding ((∑ y, v y) x)‖ ^ 2 ≤ 2 ^ bits Y * ∑ y, ‖σ.embedding (v y x)‖ ^ 2 := by
      rw [Finset.sum_apply, map_sum]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ))
        (fun y => ‖σ.embedding (v y x)‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one] at cs
      exact cs.trans (mul_le_mul_of_nonneg_right (card_le_rpow_bits Y) (by positivity))
    refine (Finset.sum_le_sum (fun x _ => entry x)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun y _ => (show ∑ x, ‖σ.embedding (v y x)‖ ^ 2 ≤ _ from h y)))
      (by positivity)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_comm, two_add,
      mul_pow, pow_two ((2 : ℝ) ^ bits Y), mul_assoc]
    gcongr
    exact card_le_rpow_bits _

lemma Small.prod {w : FinPorts K} {I : Type*} (s : Finset I)
    (a : I → ℝ) (v : I → K) (h : ∀ i, Small w (a i) (v i)) :
    Small w (∑ i ∈ s, a i) (∏ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact .of_int isIntegral_one
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i).mul ih

lemma Fits.pi [DecidableEq Y] {v : Y → X → K} {a : Y → ℝ}
    (h : ∀ y, Fits t (v y) (a y)) :
    Fits t (tpi v) (∑ y, a y) := by
  cases t with
  | inl => exact fun x => .prod _ _ _ (fun y => h y _)
  | inr σ =>
    simp only [Fits, tpi_apply, map_prod, norm_prod,
      Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), ← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun y x => ‖σ.embedding (v y x)‖ ^ 2)]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun y _ => h y)

end

/-- Price bound, required only on nonzero tensors. -/
def AtMost (p : Price K S) (x : Obj K S) (b : ℝ) : Prop :=
  x ≠ 0 → p x ≤ b

variable {p : Price K S} {x : Obj K S} {b b' : ℝ}
  {I : Type} [Finite I] {L : Layout S X} {g : I → S}

lemma AtMost.zero : AtMost p 0 b := fun h => (h rfl).elim

lemma AtMost.mono (h : AtMost p x b) (le : b ≤ b') : AtMost p x b' :=
  fun hx => (h hx).trans le

lemma AtMost.prod {x : Y → Obj K S} {b : Y → ℝ} (h : ∀ i, AtMost p (x i) (b i)) :
    AtMost p (∏ i, x i) (∑ i, b i) := by
  intro hn
  exact (p.prod_le _ _).trans
    (Finset.sum_le_sum fun i hi => h i (Finset.prod_ne_zero_iff.mp hn i hi))

lemma AtMost.pi {n : ℕ} {v : Fin n → X → K} {b : Fin n → ℝ}
    (h : ∀ i, AtMost p (Raw.of L (v i)).obj (b i)) :
    AtMost p (Raw.of (L.pow n) (tpi v)).obj (∑ i, b i) := by
  change AtMost p (Raw.pi (fun i => Raw.of L (v i))).obj _
  rw [Raw.pi_obj]
  exact prod h

variable [Laws]

lemma AtMost.sum (hg : L.supp ⊆ Set.range g)
    {v : Y → X → K} (h : ∀ i, AtMost p (Raw.of L (v i)).obj b) :
    AtMost p (Raw.of L (∑ i, v i)).obj (b + p.width g * bits Y) := by
  intro hn
  obtain ⟨i, hi⟩ : ∃ i, (Raw.of L (v i)).obj ≠ 0 := by
    by_contra! he
    exact hn (Raw.obj_zero.mpr (Finset.sum_eq_zero fun i _ => Raw.obj_zero.mp (he i)))
  have : Nonempty Y := ⟨i⟩
  obtain ⟨j, hj⟩ := Laws.summation p L v g hg
  refine hj.trans (add_le_add_left ?_ _)
  by_cases e : (Raw.of L (v j)).obj = 0
  · rw [e, p.zero]
    exact (p.nonneg _).trans (h i hi)
  · exact h j e

omit [Laws] in
private lemma tally {n : ℕ} (f : Fin n → Y) (j : Y → ℤ) :
    ∑ i, j (f i) = ∑ y, ((wordType f y).val : ℤ) * j y := by
  rw [← Fintype.sum_fiberwise f]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only [wordType]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i _ => congrArg j i.property

omit [Laws] in
private lemma fiber_le {n : ℕ} (a : Bool → Fin (n + 1)) :
    bits {f // wordType f = a} ≤ n := by
  rcases isEmpty_or_nonempty {f // wordType f = a} with he | ⟨⟨f, rfl⟩⟩
  · simp [bits]
  · simpa using bits_wordType_fiber f (fun _ => 1)
      (by rw [Fintype.sum_bool, Real.rpow_neg_one]; norm_num)

/-- Criterion for getting a bond from binary splittings. The hypothesis
budgets for one bit of summation (width on the pricing side, one on the
size side) per copy. -/
theorem Bond.binary [NumberField K] [Ports K]
    {D : Type*} {P : Policy K S D} {v : X → K} {u : Till K → ℝ}
    {a : ℝ} {b : D → ℝ}
    (hv : IntegralEntries v) (hg : L.supp ⊆ Set.range g) (hu : tax u ≤ a)
    (split : ∀ t, ∃ (w : Bool → X → K) (j : Bool → ℤ),
      v = ∑ i, w i ∧
      ∀ i, Fits t (w i) (u t - 1 + j i) ∧
        ∀ k, AtMost (P.price k) (Raw.of L (w i)).obj
          (b k - (P.price k).width g - P.slope k * j i)) :
    Bond P (Raw.of L v).obj a b := by
  intro _
  refine ⟨X, inferInstance, L, v, .refl _, Fintype.card Bool, fun n =>
    ⟨hv.pow n, (fun t => n * u t), by rw [tax_scale]; gcongr, fun t => ?_⟩⟩
  obtain ⟨w, j, eq, e⟩ := split t
  let T := Bool → Fin (n + 1)
  let wt (r : T) : ℤ := ∑ i, ((r i).val : ℤ) * j i
  let word (f : Fin n → Bool) := tpi (fun i => w (f i))
  refine ⟨T, inferInstance, by rw [two_charge]; simp [T],
    (fun r => ∑ f : {f // wordType f = r}, word f.val), wt, fun x => ?_, fun r => ?_⟩
  · simp only [tpow_apply, eq, Finset.sum_apply]
    exact (Fintype.prod_sum (fun i k => w k (x i))).trans
      (Fintype.sum_fiberwise wordType (fun f => word f x)).symm
  let F := {f // wordType f = r}
  have wt_eq (f : F) : ∑ i, (j (f.val i) : ℝ) = (wt r : ℝ) := by
    rw [← Int.cast_sum, tally, f.property]
  have low : bits F ≤ _ := fiber_le r
  constructor
  · have each (f : F) : Fits t (word f.val) (n * (u t - 1) + wt r) := by
      simpa only [Finset.sum_add_distrib, wt_eq f,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        using Fits.pi (fun i => (e (f.val i)).1)
    exact (Fits.sum each).mono (by linarith only [low])
  · intro hn k
    have each (f : F) : AtMost (P.price k) (Raw.of (L.pow n) (word f.val)).obj
        (n * (b k - (P.price k).width g) - P.slope k * wt r) := by
      simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, wt_eq f,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_sub] using AtMost.pi (fun i => (e (f.val i)).2 k)
    have est := AtMost.sum ((L.supp_pow n).trans hg) each hn
    linarith only [est, mul_le_mul_of_nonneg_left low ((P.price k).width_nonneg g)]

end ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

/-! ### OAI.NumberTheory.HeckeWeil.T.Coffer.Discount -/
/-!
# Discount from a height failure

Starting from column approximations on a sufficiently large
block, build a tile which pays a discounted rate. Even when
priced at small scale and with errors, given estimates on
finitely many objects.
-/

noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

open Tensor TensorPrice
open scoped Classical

variable {K S X Y : Type} [Field K] [NumberField K] [Ports K] [Fintype X] [Fintype Y]

/-- One tile paying a discounted bill. -/
structure Discount (p : Price K S) where
  tile : Obj K S
  live : tile ≠ 0
  tests : Finset (Obj K S)
  slope : ℝ
  nonneg : 0 ≤ slope
  bond {T : Type} {I : Type 1}
      (f : S → T) (P : Policy K T I) (scale err : I → ℝ) :
    (∀ i, 0 ≤ scale i) →
    (∀ i, P.slope i = scale i * slope) →
    (∀ i, ∀ x ∈ tests, P.price i (Obj.map f x) ≤ scale i * p x + err i) →
    Bond P (Obj.map f tile) (-1)
      (fun i => scale i * (p tile - 20) + 2 * err i)

variable [Laws] [Finite S] {p : Price K S} {L : Layout S X} {v : X → K}

private lemma discount_binary (hn : (Raw.of L v).obj ≠ 0)
    (hv : IntegralEntries v) {u : Till K → ℝ} (hu : tax u ≤ -1)
    {r : ℝ} (hr : 0 ≤ r)
    (split : ∀ t, ∃ (w : Bool → X → K) (j : Bool → ℤ),
      v = ∑ i, w i ∧
      ∀ i, Fits t (w i) (u t - 1 + j i) ∧
        AtMost p (Raw.of L (w i)).obj
          (p (Raw.of L v).obj - 20 - p.width id - r * j i)) :
    Nonempty (Discount p) := by
  choose w j eq h using split
  let bit : Obj K S := (Raw.label K id (Fin 2)).obj
  let F := fun a : Till K × Bool => (Raw.of L (w a.1 a.2)).obj
  refine ⟨⟨_, hn, insert bit (Finset.univ.image F), _, hr, ?_⟩⟩
  intro T I f P scale err nn sl low
  have supp : (L.map f).supp ⊆ Set.range f := by
    rw [Layout.supp_map]
    exact Set.image_subset_range _ _
  refine Bond.binary hv supp hu (fun t => ⟨w t, j t, eq t, fun i =>
    ⟨(h t i).1, fun k live => ?_⟩⟩)
  have width : (P.price k).width f ≤ scale k * p.width id + err k := by
    refine ((P.price k).width_pull f id).symm.le.trans ?_
    exact low k bit (Finset.mem_insert_self ..)
  let x := (Raw.of L (w t i)).obj
  change Obj.map f x ≠ 0 at live
  have lx : x ≠ 0 := fun e => live (by rw [e, map_zero])
  apply (low k x (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨(t, i), Finset.mem_univ _, rfl⟩))).trans
  rw [sl]
  linarith only [width, mul_le_mul_of_nonneg_left ((h t i).2 lx) (nn k)]

omit [NumberField K] [Ports K] in
private lemma cost_other (e : X → K)
    (h : AtMost p (Raw.of L (v - e)).obj (p (Raw.of L v).obj)) :
    p (Raw.of L e).obj ≤ p (Raw.of L v).obj + p.width id := by
  have rel : Obj.Res (Raw.of L (v - e)).obj (Raw.of L (-(v - e))).obj := by
    apply Obj.res_obj.mpr
    rw [show -(v - e) = (fun i => (v - e) i * (-1)) from
      funext fun _ => (mul_neg_one _).symm]
    exact Layout.res_mul _ (L.pure_const _)
  calc
    _ = p (Raw.of L (v + -(v - e))).obj := by rw [← sub_eq_add_neg, sub_sub_cancel]
    _ ≤ _ := by
      refine (p.add_le L _ _ id (by simp)).trans
        (add_le_add_left (max_le le_rfl ((p.res rel).trans ?_)) _)
      by_cases n : (Raw.of L (v - e)).obj = 0
      · rw [n, p.zero]; exact p.nonneg _
      · exact h n

open Filter

/-- Height obstruction on a finite site set. -/
def Fence (K S : Type) [Field K] [NumberField K] [Ports K] (p : Price K S) : Prop :=
  ∀ {X} [Fintype X] (L : Layout S X) (v : X → K),
    v ≠ 0 → IntegralEntries v →
    ∀ (a : Till K → ℝ), tax a < 0 → ∀ δ : ℝ, 0 < δ →
      ¬ ∃ᶠ n : ℕ in atTop, ∀ t, ∃ e, Fits t e (n * a t) ∧
        AtMost p (Raw.of (L.pow n) (tpow v n - e)).obj
          (n * (p (Raw.of L v).obj - δ))

omit [Laws] in
lemma eventually_large {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, a ≤ n * c := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (a / c))] with _ hn
  exact (div_le_iff₀ hc).mp hn

omit [Laws] in
private theorem fits_shift (hv : IntegralEntries v) (a : Till K → ℝ) :
    ∃ C : ℕ, (0 : ℝ) < C ∧ ∀ t, Fits t v (a t + C) := by
  obtain ⟨b, hb⟩ := solid_fits hv
  obtain ⟨m, hm⟩ := (Set.finite_range (fun t => b - a t)).bddAbove
  obtain ⟨C, hc⟩ := exists_nat_gt (max m 0)
  exact ⟨C, (le_max_right ..).trans_lt hc, fun t => (hb t).mono
    (by have h : b - a t ≤ m := hm ⟨t, rfl⟩
        linarith only [h, (le_max_left ..).trans hc.le])⟩

/-- If a discount tile is impossible, the height obstruction holds. -/
theorem fence_of_no_discount (ng : Discount p → False) : Fence K S p := by
  intro X tX L v hn hv a ha δ hd fail
  obtain ⟨C, hc, fit⟩ := fits_shift hv a
  let r := δ / 2 / C
  have hr : 0 < r := div_pos (half_pos hd) hc
  have rC : r * C = δ / 2 := div_mul_cancel₀ _ hc.ne'
  obtain ⟨M, hM⟩ := (eventually_large hr (20 + 2 * p.width id)).exists
  obtain ⟨n, choose, taxroom, room⟩ := (fail.and_eventually
    ((eventually_large (neg_pos.mpr ha) (M + 3)).and
    (eventually_large (half_pos hd) (20 + p.width id)))).exists
  have block : (Raw.of (L.pow n) (tpow v n)).obj = (Raw.of L v).obj ^ n :=
    (Raw.of L v).power_obj n
  have live : (Raw.of (L.pow n) (tpow v n)).obj ≠ 0 :=
    block.symm ▸ pow_ne_zero n (mt Raw.obj_zero.mp hn)
  let u := fun t => n * a t + ((M : ℝ) + 2)
  have hu : tax u ≤ -1 := by
    rw [tax_add, tax_const, tax_scale]
    linarith only [taxroom]
  apply ng
  apply Classical.choice
  refine discount_binary live (hv.pow n) hu hr.le ?_
  intro t
  obtain ⟨e, he, low⟩ := choose t
  refine ⟨(fun i => if i then tpow v n - e else e),
    (fun i => if i then n * C else -(M : ℤ)),
    by simp, ?_⟩
  intro i
  cases i with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
    refine ⟨he.mono (by unfold u; linarith only), fun _ => ?_⟩
    have weak : AtMost p (Raw.of (L.pow n) (tpow v n - e)).obj
        (p (Raw.of (L.pow n) (tpow v n)).obj) := by
      refine low.mono ?_
      rw [block, p.pow]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ hd.le) (Nat.cast_nonneg _)
    exact (cost_other e weak).trans (by linarith only [hM])
  | true =>
    simp only [↓reduceIte, Int.cast_mul, Int.cast_natCast]
    refine ⟨?_, low.mono ?_⟩
    · rw [sub_eq_add_neg (tpow v n)]
      refine (((fit t).pow n).add (he.neg.mono ?_)).mono ?_
      · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc.le)
          (Nat.cast_nonneg _)
      · unfold u
        linarith only [Nat.cast_nonneg (α := ℝ) M]
    · rw [block, p.pow, mul_left_comm r, rC]
      linarith only [room]

end ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorHeight.PlaceGrid

/-! ### OAI.NumberTheory.HeckeWeil.T.Cube.Grid -/
noncomputable section

namespace ErhDzBsd.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Finset
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] {m n : ℕ} {x y : ι → ℕ}

section Positions

variable (v : ι → E)

/-- Position for a grid with `n` steps per axis. -/
def pos (n : ℕ) (x : ι → ℕ) : E := ∑ i, ((x i : ℝ) / n) • v i

/-- Sum of lengths; bounds distance used through the box. -/
def extent : ℝ := ∑ i, ‖v i‖

omit [InnerProductSpace ℝ E] in
lemma extent_nonneg : 0 ≤ extent v := sum_nonneg fun _ _ => norm_nonneg _

omit [InnerProductSpace ℝ E] in
lemma norm_le_extent (i : ι) : ‖v i‖ ≤ extent v :=
  single_le_sum (f := fun i => ‖v i‖) (fun _ _ => norm_nonneg _) (mem_univ _)

lemma pos_add (n : ℕ) (x y : ι → ℕ) : pos v n (x + y) = pos v n x + pos v n y := by
  simp [pos, add_div, add_smul, sum_add_distrib]

lemma pos_step (n : ℕ) (i : ι) (k : ℕ) :
    pos v n (step i k) = ((k : ℝ) / n) • v i := by
  unfold pos
  rw [sum_eq_single i]
  · rw [step_self]
  · intro j _ h
    simp [step_of_ne h]
  · simp

lemma dist_pos_step (n : ℕ) (x : ι → ℕ) (i : ι) (k : ℕ) :
    dist (pos v n x) (pos v n (x + step i k)) = ((k : ℝ) / n) * ‖v i‖ := by
  rw [dist_comm, pos_add, dist_eq_norm, add_sub_cancel_left, pos_step,
    norm_smul, Real.norm_of_nonneg (by positivity)]

lemma norm_pos (hx : x ∈ box ι m) (n : ℕ) :
    ‖pos v n x‖ ≤ ((m : ℝ) / n) * extent v := by
  refine (norm_sum_le ..).trans ?_
  rw [extent, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  gcongr
  exact mem_box.mp hx i

lemma norm_pos_self (hn : 0 < n) (hx : x ∈ box ι n) : ‖pos v n x‖ ≤ extent v := by
  simpa [show (n : ℝ) ≠ 0 by positivity] using norm_pos v hx n

lemma dist_pos_add (x : ι → ℕ) (hy : y ∈ box ι m) (n : ℕ) :
    dist (pos v n x) (pos v n (x + y)) ≤ ((m : ℝ) / n) * extent v := by
  rw [dist_comm, pos_add, dist_eq_norm, add_sub_cancel_left]
  exact norm_pos v hy n

end Positions

section Cells

variable {b : ℕ}

lemma cell_dist (hb : 0 < b) (v : ι → E) (n : ℕ) (x : ι → ℕ) :
    dist (pos v n (cell b x)) (pos v (n * b) x) ≤ (n : ℝ)⁻¹ * extent v := by
  let y : ι → ℕ := fun i => cell b x i * b
  let z : ι → ℕ := fun i => x i % b
  have py : pos v n (cell b x) = pos v (n * b) y := by
    simp [pos, y, mul_div_mul_right _ _ (show (b : ℝ) ≠ 0 by positivity)]
  have hz : z ∈ box ι b := mem_box.mpr fun _ => (Nat.mod_lt _ hb).le
  have e : y + z = x := by
    ext i
    change (x i / b) * b + _ = _
    rw [Nat.mul_comm]
    exact Nat.div_add_mod ..
  rw [py]
  have := dist_pos_add v y hz (n * b)
  rw [e, Nat.cast_mul, div_mul_eq_div_div_swap, div_self (by positivity), one_div] at this
  exact this

end Cells

variable (r b : Batch)

/-- Reference placement. -/
def refPos (v : ι → E) : Boundary ι r → E
  | .inl x => pos v r.side x.val
  | .inr (some i) => (r.n : ℝ) • v i
  | .inr none => Classical.epsilon (fun x => ‖x‖ = 1)

variable {r b}

lemma ref_anchor (v : ι → E) (hx : x ∈ box ι (r.side + 1)) :
    refPos r v (anchor r x) = pos v r.side x := by
  simp [anchor, refPos, val_clip hx]

lemma ref_unit [Nontrivial E] (r) (v : ι → E) :
    dist (refPos r v (anchor r 0)) (refPos r v (.inr none)) = 1 := by
  rw [ref_anchor _ (zero_box ..)]
  simpa [pos, refPos] using Classical.epsilon_spec (exists_norm_eq E zero_le_one)

lemma ref_pins (v : ι → E) (c : Cell ι r) (z : Corner ι) :
    dist (refPos r v (anchor r c.val)) (refPos r v (pins c z)) ≤ r.h ^ 2 * extent v := by
  rw [ref_anchor _ (cell_plus c), pins, ref_anchor _ (pins_mem c z), ← r.inv_side]
  simpa only [Nat.cast_one, one_div] using dist_pos_add v c.val z.property r.side

end ErhDzBsd.NumberTheory.Transcendence.Schanuel.Cube.FlatGrid
