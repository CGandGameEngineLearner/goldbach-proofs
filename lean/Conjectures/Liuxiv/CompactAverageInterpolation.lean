import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

noncomputable section
namespace Liuxiv.CompactAverageInterpolation
open MeasureTheory

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    (M D : Subalgebra ℂ (Module.End ℂ V))

def averaged (T : Module.End ℂ V) : Prop :=
  ∃ (K : Type) (_ : MeasurableSpace K) (μ : Measure K)
    (w : K → ℂ) (a b : K → Module.End ℂ V),
    (∀ t, a t ∈ M ∧ b t ∈ D) ∧
    ∀ x : V, ∀ f : Module.Dual ℂ V,
      Integrable (fun t => w t * f ((a t * b t) x)) μ ∧
      f (T x) = ∫ t, w t * f ((a t * b t) x) ∂μ

def operators := Algebra.adjoin ℂ
  ((M : Set (Module.End ℂ V)) ∪ (D : Set (Module.End ℂ V)) ∪ {T | averaged M D T})

/- Source: Jihao Liu, liuxiv 2612.0205v1, pp. 36–37, proof of Theorem 4.4.
The finite tuple argument follows the project plan for T000294. -/
/- The product of the two underlying submodules consists of finite sums of
separated operators. Commuting the middle factors makes it closed under
composition, including when the two algebras are internally noncommutative. -/
private abbrev sums := Subalgebra.toSubmodule M * Subalgebra.toSubmodule D

private theorem separated {a b : Module.End ℂ V} (ha : a ∈ M) (hb : b ∈ D) :
    a * b ∈ sums M D :=
  Submodule.mul_mem_mul (M := Subalgebra.toSubmodule M) (N := Subalgebra.toSubmodule D) ha hb

private theorem composed (comm : ∀ a ∈ M, ∀ b ∈ D, Commute a b)
    {s t : Module.End ℂ V} (hs : s ∈ sums M D) (ht : t ∈ sums M D) :
    s * t ∈ sums M D := by
  refine Submodule.mul_induction_on hs ?_ ?_
  · intro a ha b hb
    refine Submodule.mul_induction_on ht ?_ ?_
    · intro c hc d hd
      rw [(comm c hc b hb).symm.mul_mul_mul_comm]
      exact separated M D (M.mul_mem ha hc) (D.mul_mem hb hd)
    · intro x y hx hy
      rw [mul_add]
      exact (sums M D).add_mem hx hy
  · intro x y hx hy
    rw [add_mul]
    exact (sums M D).add_mem hx hy

private def evaluate {I : Type} (x : I → V) : Module.End ℂ V →ₗ[ℂ] (I → V) where
  toFun s i := s (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/- Separate the entire tuple in the image of the evaluation map. A functional
on the finite product is a sum of coordinate functionals, so only the given
scalar integrals occur. No integrability of a vector-valued map is needed. -/
private theorem interpolateAverage {T : Module.End ℂ V} (hT : averaged M D T)
    {I : Type} [Fintype I] (x : I → V) :
    ∃ s ∈ sums M D, ∀ i, s (x i) = T (x i) := by
  classical
  obtain ⟨K, mK, μ, w, a, b, hab, hint⟩ := hT
  let W := (sums M D).map (evaluate x)
  suffices h : evaluate x T ∈ W by
    obtain ⟨s, hs, he⟩ := Submodule.mem_map.mp h
    exact ⟨s, hs, fun i => congrFun he i⟩
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp
  intro φ hφ
  let f : I → Module.Dual ℂ V := fun i =>
    φ.comp (LinearMap.single ℂ (fun _ : I => V) i)
  have splitEval (s : Module.End ℂ V) :
      ∑ i, f i (s (x i)) = φ (evaluate x s) := by
    change ∑ i, φ (Pi.single i (evaluate x s i)) = φ (evaluate x s)
    rw [← map_sum, LinearMap.sum_single_apply]
  let g : I → K → ℂ := fun i t => w t * f i ((a t * b t) (x i))
  have hz (t : K) : ∑ i, g i t = 0 := by
    dsimp only [g]
    rw [← Finset.mul_sum, splitEval]
    have hm : evaluate x (a t * b t) ∈ W :=
      ⟨_, separated M D (hab t).1 (hab t).2, rfl⟩
    rw [(Submodule.mem_dualAnnihilator φ).mp hφ _ hm, mul_zero]
  calc
    φ (evaluate x T) = ∑ i, f i (T (x i)) := (splitEval T).symm
    _ = ∑ i, ∫ t, g i t ∂μ :=
      Finset.sum_congr rfl fun i _ => (hint (x i) (f i)).2
    _ = ∫ t, ∑ i, g i t ∂μ :=
      (integral_finsetSum Finset.univ (f := g) fun i _ => (hint (x i) (f i)).1).symm
    _ = 0 := by simp only [hz, integral_zero]

/- For a composition the intermediate tuple is fixed before replacing
the outer operator. The same replacement works at every coordinate. -/
private theorem interpolate (comm : ∀ a ∈ M, ∀ b ∈ D, Commute a b)
    {r : Module.End ℂ V} (hr : r ∈ operators M D) :
    ∀ {I : Type} [Fintype I] (x : I → V), ∃ s ∈ sums M D, ∀ i, s (x i) = r (x i) := by
  unfold operators at hr
  induction hr using Algebra.adjoin_induction with
  | mem r hr =>
    intro I inst x
    rcases hr with (h | h) | h
    · exact ⟨r, by simpa only [mul_one] using separated M D h D.one_mem, fun _ => rfl⟩
    · exact ⟨r, by simpa only [one_mul] using separated M D M.one_mem h, fun _ => rfl⟩
    · exact interpolateAverage M D h x
  | algebraMap c =>
    intro I inst x
    refine ⟨algebraMap ℂ (Module.End ℂ V) c, ?_, fun _ => rfl⟩
    simpa only [mul_one] using separated M D (M.algebraMap_mem c) D.one_mem
  | add r t _ _ ir it =>
    intro I inst x
    obtain ⟨s, hs, h⟩ := ir x
    obtain ⟨u, hu, k⟩ := it x
    exact ⟨s + u, (sums M D).add_mem hs hu, fun i => congrArg₂ (· + ·) (h i) (k i)⟩
  | mul r t _ _ ir it =>
    intro I inst x
    obtain ⟨u, hu, k⟩ := it x
    obtain ⟨s, hs, h⟩ := ir (fun i => t (x i))
    refine ⟨s * u, composed M D comm hs hu, fun i => ?_⟩
    change s (u (x i)) = r (t (x i))
    rw [k i]
    exact h i

theorem simultaneous (comm : ∀ a ∈ M, ∀ b ∈ D, Commute a b) :
    (∀ (I : Type) [Fintype I] (x : I → V), ∀ r ∈ operators M D,
      ∃ s ∈ Algebra.adjoin ℂ ((M : Set (Module.End ℂ V)) ∪ (D : Set (Module.End ℂ V))),
        ∀ i, s (x i) = r (x i)) ∧
    (∀ r ∈ operators M D, ∀ x y : V, (r x, r y) ∈
      Submodule.span ℂ {z : V × V | ∃ a ∈ M, ∃ b ∈ D, z = ((a*b) x, (a*b) y)}) ∧
    ∀ W : Submodule ℂ V,
      (∀ r ∈ operators M D, ∀ x ∈ W, r x ∈ W) ↔
      (∀ a ∈ M, ∀ x ∈ W, a x ∈ W) ∧ (∀ b ∈ D, ∀ x ∈ W, b x ∈ W) := by
  refine ⟨?_, ?_, ?_⟩
  · intro I inst x r hr
    obtain ⟨s, hs, h⟩ := interpolate M D comm hr x
    refine ⟨s, ?_, h⟩
    refine Submodule.mul_induction_on hs ?_ (fun _ _ hx hy => add_mem hx hy)
    intro a ha b hb
    exact mul_mem (Algebra.subset_adjoin (Or.inl ha)) (Algebra.subset_adjoin (Or.inr hb))
  · intro r hr x y
    obtain ⟨s, hs, h⟩ := interpolate M D comm hr (fun i : Bool => if i then x else y)
    have hx : s x = r x := h true
    have hy : s y = r y := h false
    rw [← hx, ← hy]
    refine Submodule.mul_induction_on hs ?_ ?_
    · intro a ha b hb
      exact Submodule.subset_span ⟨a, ha, b, hb, rfl⟩
    · intro u v hu hv
      exact add_mem hu hv
  · intro W
    constructor
    · intro h
      unfold operators at h
      exact ⟨fun a ha => h a (Algebra.subset_adjoin (Or.inl (Or.inl ha))),
        fun b hb => h b (Algebra.subset_adjoin (Or.inl (Or.inr hb)))⟩
    · rintro ⟨hM, hD⟩ r hr x hx
      obtain ⟨s, hs, h⟩ := interpolate M D comm hr (fun _ : Unit => x)
      have he : s x = r x := h ()
      rw [← he]
      refine Submodule.mul_induction_on hs ?_ (fun _ _ hu hv => W.add_mem hu hv)
      intro a ha b hb
      exact hM a ha _ (hD b hb x hx)

/- In a separated product the two corners can be computed independently.
The second corner commutes with q even if D is noncommutative. -/
private theorem corner (comm : ∀ a ∈ M, ∀ b ∈ D, Commute a b)
    {p q : Module.End ℂ V} (hp : p ∈ M) (hq : q ∈ D) (iq : q*q = q)
    (sph : ∀ a ∈ M, ∀ b ∈ M, Commute (p*a*p) (p*b*p))
    {a d b : Module.End ℂ V} (ha : a ∈ M) (hd : d ∈ D) (hb : b ∈ M) :
    Commute (p*q*(a*d)*(p*q)) (p*q*b*(p*q)) := by
  have factor (c : Module.End ℂ V) (hc : c ∈ M) (u : Module.End ℂ V) (hu : u ∈ D) :
      p*q*(c*u)*(p*q) = (p*c*p)*(q*u*q) := by
    rw [(comm c hc q hq).symm.mul_mul_mul_comm,
      (comm p hp (q*u) (D.mul_mem hq hu)).symm.mul_mul_mul_comm]
  have right : p*q*b*(p*q) = (p*b*p)*q := by
    simpa only [mul_one, iq] using factor b hb 1 D.one_mem
  have center : Commute (q*d*q) q := by
    show q*d*q*q = q*(q*d*q)
    rw [mul_assoc (q*d) q q, iq, ← mul_assoc q (q*d) q, ← mul_assoc q q d, iq]
  rw [factor a ha d hd, right]
  exact ((sph a ha b hb).mul_right (comm _ (M.mul_mem (M.mul_mem hp ha) hp) q hq)).mul_left
    ((comm _ (M.mul_mem (M.mul_mem hp hb) hp) _ (D.mul_mem (D.mul_mem hq hd) hq)).symm.mul_right
      center)

theorem compression (comm : ∀ a ∈ M, ∀ b ∈ D, Commute a b)
    (p q : Module.End ℂ V) (hp : p ∈ M) (hq : q ∈ D)
    (ip : p*p = p) (iq : q*q = q)
    (sph : ∀ a ∈ M, ∀ b ∈ M, Commute (p*a*p) (p*b*p)) :
    let e := p*q
    (∀ r ∈ operators M D, ∀ b ∈ M, Commute (e*r*e) (e*b*e)) ∧
    ∀ v : V, e v = v → ∀ S : Set (Module.End ℂ V), S ⊆ M →
      (Submodule.span ℂ {x | ∃ r ∈ operators M D, ∃ b ∈ S, x = r ((e*b*e) v)}).map e =
      Submodule.span ℂ {x | ∃ b ∈ S, ∃ r ∈ operators M D, x = (e*b*e) ((e*r*e) v)} := by
  let e := p*q
  have idem : e*e = e := by
    unfold e
    rw [(comm p hp q hq).symm.mul_mul_mul_comm, ip, iq]
  have hc : ∀ r ∈ operators M D, ∀ b ∈ M, Commute (e*r*e) (e*b*e) := by
    intro r hr b hb
    apply LinearMap.ext
    intro x
    let B := e*b*e
    obtain ⟨s, hs, h⟩ := interpolate M D comm hr
      (fun i : Bool => if i then e (B x) else e x)
    have hx : s (e (B x)) = r (e (B x)) := h true
    have hy : s (e x) = r (e x) := h false
    change e (r (e (B x))) = B (e (r (e x)))
    rw [← hx, ← hy]
    refine Submodule.mul_induction_on hs ?_ ?_
    · intro a ha d hd
      exact DFunLike.congr_fun (corner M D comm hp hq iq sph ha hd hb).eq x
    · intro u v hu hv
      simp only [LinearMap.add_apply, map_add, hu, hv]
  refine ⟨hc, ?_⟩
  intro v _ S hS
  change (Submodule.span ℂ {x | ∃ r ∈ operators M D, ∃ b ∈ S, x = r ((e*b*e) v)}).map e =
    Submodule.span ℂ {x | ∃ b ∈ S, ∃ r ∈ operators M D, x = (e*b*e) ((e*r*e) v)}
  have he (r : Module.End ℂ V) (hr : r ∈ operators M D) (b : Module.End ℂ V) (hb : b ∈ S) :
      e (r ((e*b*e) v)) = (e*b*e) ((e*r*e) v) := by
    have hf : e * (e*b*e) = e*b*e := by
      rw [← mul_assoc e (e*b) e, ← mul_assoc e e b, idem]
    have hfix : e ((e*b*e) v) = (e*b*e) v := DFunLike.congr_fun hf v
    calc
      e (r ((e*b*e) v)) = e (r (e ((e*b*e) v))) := by rw [hfix]
      _ = (e*b*e) ((e*r*e) v) := DFunLike.congr_fun (hc r hr b (hS hb)).eq v
  rw [Submodule.map_span]
  apply congrArg (Submodule.span ℂ)
  ext x
  constructor
  · rintro ⟨_, ⟨r, hr, b, hb, rfl⟩, rfl⟩
    exact ⟨b, hb, r, hr, he r hr b hb⟩
  · rintro ⟨b, hb, r, hr, rfl⟩
    exact ⟨_, ⟨r, hr, b, hb, rfl⟩, he r hr b hb⟩

end Liuxiv.CompactAverageInterpolation
