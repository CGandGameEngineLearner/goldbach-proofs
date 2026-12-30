import GroupSpectrum
import Mathlib

/- EDGE-Public IV C3. Trace pairing for finite-dimensional regular representations.
https://github.com/LUOLINGc325/EDGE-Public/tree/main/papers/function-field-ramanujan-and-reciprocity -/

section SourceEntire
open Module ComplexConjugate
noncomputable section
namespace GRMirror

def entire : Submodule ℂ (ℂ → ℂ) where
  carrier := { f | Differentiable ℂ f }
  zero_mem' := differentiable_const _
  add_mem' := fun h k => Differentiable.add h k
  smul_mem' := fun c _ h => Differentiable.const_smul h c

def D : End ℂ entire where
  toFun f := ⟨deriv f.val, Differentiable.deriv f.property⟩
  map_add' f g := by
    ext z
    exact deriv_add ((show Differentiable ℂ f.val from f.property) z)
      ((show Differentiable ℂ g.val from g.property) z)
  map_smul' c f := by
    ext z
    exact deriv_const_smul c ((show Differentiable ℂ f.val from f.property) z)

def prod (f g : entire) : entire :=
  ⟨f.val * g.val, Differentiable.mul f.property g.property⟩

abbrev W := D.maxGenEigenspace
abbrev delta (a : ℂ) := D - a • (1 : End ℂ entire)

lemma rule (a b : ℂ) (f g : entire) :
    delta (a+b) (prod f g) = prod (delta a f) g + prod f (delta b g) := by
  apply Subtype.ext
  funext z
  change deriv (f.val * g.val) z - (a+b)* (f.val z * g.val z) =
    (deriv f.val z - a * f.val z)*g.val z + f.val z*(deriv g.val z - b*g.val z)
  rw [deriv_mul ((show Differentiable ℂ f.val from f.property) z)
    ((show Differentiable ℂ g.val from g.property) z)]
  ring

lemma lower {a : ℂ} {f : entire} (h : delta a f ∈ W a) : f ∈ W a := by
  rw [End.mem_maxGenEigenspace] at h ⊢
  obtain ⟨n, hn⟩ := h
  exact ⟨n+1, by rw [pow_succ]; exact hn⟩

lemma weight_mul {a b : ℂ} {f g : entire} (h : f ∈ W a) (k : g ∈ W b) :
    prod f g ∈ W (a+b) := by
  rw [End.mem_maxGenEigenspace] at h k
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := k
  induction n generalizing f g m with
  | zero =>
    simp at hn
    subst f
    rw [show prod 0 g = 0 by ext z; simp [prod]]
    exact Submodule.zero_mem _
  | succ n ih =>
    induction m generalizing g with
    | zero =>
      simp at hm
      subst g
      rw [show prod f 0 = 0 by ext z; simp [prod]]
      exact Submodule.zero_mem _
    | succ m jh =>
      apply lower
      rw [rule]
      rw [pow_succ] at hn
      refine Submodule.add_mem _ (ih (m := m+1) hn hm) (jh ?_)
      rw [pow_succ] at hm
      exact hm

theorem assemble {V : Type*} [AddCommGroup V] [Module ℂ V] (X : End ℂ V)
    {U : Type*} [AddCommGroup U] [Module ℂ U] (L : V →ₗ[ℂ] U) (hL : Function.Injective L)
    (p : ℂ → ℂ) :
    ∃ T : U →ₗ[ℂ] U, ∀ a v, v ∈ X.maxGenEigenspace a → T (L v) = p a • L v := by
  classical
  let A := X.maxGenEigenspace
  let F := DFinsupp.lsum ℕ (fun a => (A a).subtype)
  let H := DFinsupp.lsum ℕ (fun a => p a • (A a).subtype)
  obtain ⟨B,hB⟩ := (L.comp F).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (hL.comp X.independent_maxGenEigenspace.dfinsupp_lsum_injective))
  refine ⟨L.comp (H.comp B), fun a v hv => ?_⟩
  let x : Π₀ a, ↥(A a) := DFinsupp.single a (⟨v,hv⟩ : A a)
  have hx : F x = v := DFinsupp.lsum_single ℕ _ _ _
  have he := LinearMap.congr_fun hB x
  change B (L (F x)) = x at he
  rw [hx] at he
  change L (H (B (L v))) = _
  rw [he, show H x = p a • v from DFinsupp.lsum_single ℕ _ _ _, map_smul]

def mirror (t : ℂ) := (assemble D entire.subtype entire.subtype_injective
    (fun a => Complex.exp (conj a * t))).choose

lemma mirror_on (t a : ℂ) (f : entire) (h : f ∈ W a) :
    mirror t f.val = Complex.exp (conj a * t) • f.val :=
  (assemble D entire.subtype entire.subtype_injective
    (fun c => Complex.exp (conj c * t))).choose_spec a f h

def ev (t : ℂ) : (ℂ → ℂ) →ₗ[ℂ] ℂ := (LinearMap.proj 0).comp (mirror t)

lemma ev_on (t a : ℂ) (f : entire) (h : f ∈ W a) :
    ev t f.val = Complex.exp (conj a * t) * f.val 0 := by
  change mirror t f.val 0 = _
  rw [mirror_on t a f h]
  rfl


end GRMirror
end
end SourceEntire

section SourceRegular
open Module ComplexConjugate
noncomputable section
namespace GRMirror

def E := ⨆ a, (W a).map entire.subtype

lemma of_weight (a : ℂ) (f : entire) (h : f ∈ W a) : f.val ∈ E :=
  (le_iSup (fun a => (W a).map entire.subtype) a) (Submodule.mem_map.mpr ⟨f,h,rfl⟩)

lemma inductionE {P : (ℂ → ℂ) → Prop} {f : ℂ → ℂ} (hf : f ∈ E)
    (base : ∀ a (g : entire), g ∈ W a → P g.val)
    (add : ∀ g h, P g → P h → P (g+h)) : P f := by
  refine Submodule.iSup_induction (motive := P) (fun a => (W a).map entire.subtype) hf ?_
    (base 0 0 (Submodule.zero_mem _)) add
  intro a g hg
  obtain ⟨k,hk,rfl⟩ := Submodule.mem_map.mp hg
  exact base a k hk

lemma ev_zero {f : ℂ → ℂ} (hf : f ∈ E) : ev 0 f = f 0 := by
  refine inductionE (P := fun f => ev 0 f = f 0) hf ?_ ?_
  · intro a g h
    simp [ev_on 0 a g h]
  · intro g h hg hh
    rw [map_add, hg, hh, Pi.add_apply]

lemma multiply (t : ℂ) {f g : ℂ → ℂ} (hf : f ∈ E) (hg : g ∈ E) :
    f*g ∈ E ∧ ev t (f*g) = ev t f * ev t g := by
  refine inductionE (P := fun f => f*g ∈ E ∧ ev t (f*g) = ev t f * ev t g) hf ?_ ?_
  · intro a u hu
    refine inductionE (P := fun g => u.val*g ∈ E ∧ ev t (u.val*g) = ev t u.val * ev t g) hg ?_ ?_
    · intro b v hv
      refine ⟨of_weight _ _ (weight_mul hu hv), ?_⟩
      change ev t (prod u v).val = _
      rw [ev_on _ _ _ (weight_mul hu hv), ev_on _ _ _ hu, ev_on _ _ _ hv,
        map_add, add_mul, Complex.exp_add]
      change _ * (u.val 0 * v.val 0) = _
      ring
    · intro r s hr hs
      rw [mul_add, map_add, map_add, hr.2, hs.2, mul_add]
      exact ⟨E.add_mem hr.1 hs.1,rfl⟩
  · intro r s hr hs
    rw [add_mul, map_add, map_add, hr.2, hs.2, add_mul]
    exact ⟨E.add_mem hr.1 hs.1,rfl⟩

lemma constants (c t : ℂ) : (fun _ : ℂ => c) ∈ E ∧ ev t (fun _ => c) = c := by
  let f : entire := ⟨fun _ => c, differentiable_const _⟩
  have hf : f ∈ W 0 := by
    rw [End.mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, zero_smul, sub_zero]
    apply Subtype.ext
    funext z
    exact deriv_const z c
  exact ⟨of_weight 0 f hf, by simpa [f] using ev_on t 0 f hf⟩

open MvPolynomial
theorem polynomial {ι : Type*} (x : ι → ℂ → ℂ) (hx : ∀ i, x i ∈ E) (t : ℂ)
    (p : MvPolynomial ι ℂ) :
    (fun z => eval (fun i => x i z) p) ∈ E ∧
    ev t (fun z => eval (fun i => x i z) p) = eval (fun i => ev t (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact constants c t
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨E.add_mem hp.1 hq.1, (map_add (ev t) _ _).trans (congrArg₂ (·+·) hp.2 hq.2)⟩
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    have h := multiply t hp.1 (hx i)
    rw [hp.2] at h
    exact h


end GRMirror
end
end SourceRegular

section SourceFlow
open Module ComplexConjugate
noncomputable section
namespace GRMirror
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

def spectral (X : End ℂ V) (p : ℂ → ℂ) : End ℂ V :=
  (assemble X LinearMap.id Function.injective_id p).choose

lemma spectral_on (X : End ℂ V) (p : ℂ → ℂ) (a : ℂ) (v : V)
    (hv : v ∈ X.maxGenEigenspace a) : spectral X p v = p a • v :=
  (assemble X LinearMap.id Function.injective_id p).choose_spec a v hv

def Flow (X : End ℂ V) (U : ℂ → End ℂ V) : Prop :=
  U 0 = 1 ∧ ∀ (l : V →ₗ[ℂ] ℂ) v z, HasDerivAt (fun w => l (U w v)) (l (U z (X v))) z

variable {X : End ℂ V} {U : ℂ → End ℂ V}

lemma coeff_weight (h : Flow X U) (l : V →ₗ[ℂ] ℂ) (a : ℂ) (v : V)
    (hv : v ∈ X.maxGenEigenspace a) :
    ∃ f : entire, f.val = (fun w => l (U w v)) ∧ f ∈ W a := by
  rw [End.mem_maxGenEigenspace] at hv
  obtain ⟨n,hn⟩ := hv
  induction n generalizing v with
  | zero =>
    simp at hn
    subst v
    exact ⟨0, by ext; simp, Submodule.zero_mem _⟩
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp] at hn
    obtain ⟨g,eg,hg⟩ := ih _ hn
    let f : entire := ⟨fun w => l (U w v), show Differentiable ℂ _ from
      fun z => (h.2 l v z).differentiableAt⟩
    refine ⟨f,rfl,lower ?_⟩
    have e : delta a f = g := by
      apply Subtype.ext
      rw [eg]
      funext z
      change deriv (fun w => l (U w v)) z - a • l (U z v) = _
      rw [(h.2 l v z).deriv]
      simp
    exact e.symm ▸ hg

def reflected (X : End ℂ V) (t : ℂ) := spectral X (fun a => Complex.exp (conj a * t))
def partner (X : End ℂ V) := spectral X (fun a => conj a)

variable [FiniteDimensional ℂ V]

lemma all_weights (X : End ℂ V) (v : V) : v ∈ ⨆ a, X.maxGenEigenspace a := by
  rw [X.iSup_maxGenEigenspace_eq_top]
  exact Submodule.mem_top

theorem coefficients (h : Flow X U) (l : V →ₗ[ℂ] ℂ) (v : V) (t : ℂ) :
    (fun w => l (U w v)) ∈ E ∧ ev t (fun w => l (U w v)) = l (reflected X t v) := by
  refine Submodule.iSup_induction X.maxGenEigenspace
    (motive := fun v => (fun w => l (U w v)) ∈ E ∧
      ev t (fun w => l (U w v)) = l (reflected X t v)) (all_weights X v) ?_ ?_ ?_
  · intro a x hx
    obtain ⟨f,ef,hf⟩ := coeff_weight h l a x hx
    rw [← ef]
    refine ⟨of_weight a f hf, ?_⟩
    rw [ev_on t a f hf, ef]
    change _ * l (U 0 x) = _
    rw [h.1, reflected, spectral_on _ _ _ _ hx, map_smul]
    rfl
  · simp
    exact constants 0 t
  · intro x y hx hy
    simp only [map_add]
    exact ⟨E.add_mem hx.1 hy.1, (map_add (ev t) _ _).trans (congrArg₂ (·+·) hx.2 hy.2)⟩

theorem reflected_flow (X : End ℂ V) : Flow (partner X) (reflected X) := by
  constructor
  · ext v
    refine Submodule.iSup_induction X.maxGenEigenspace
      (motive := fun x => reflected X 0 x = x) (all_weights X v) ?_ (map_zero _) ?_
    · intro a x hx
      simp [reflected, spectral_on X _ a x hx]
    · intro x y hx hy
      rw [map_add, hx, hy]
  intro l v z
  refine Submodule.iSup_induction X.maxGenEigenspace
    (motive := fun x => HasDerivAt (fun w => l (reflected X w x))
      (l (reflected X z (partner X x))) z) (all_weights X v) ?_ ?_ ?_
  · intro a x hx
    simp only [reflected, partner, spectral_on X _ a x hx, map_smul, smul_eq_mul]
    convert (((hasDerivAt_id' z).const_mul (conj a)).cexp.mul_const (l x)) using 1
    ring
  · simpa using (hasDerivAt_const z (0 : ℂ))
  · intro x y hx hy
    simp only [map_add]
    exact hx.add hy


end GRMirror
end
end SourceFlow

section SourcePartner
open Module ComplexConjugate
noncomputable section
namespace GRMirror
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {X : End ℂ V}

lemma comm (X : End ℂ V) : Commute (X * partner X) X := by
  have e : Commute (partner X) X := by
    ext v
    refine Submodule.iSup_induction X.maxGenEigenspace
      (motive := fun x => partner X (X x) = X (partner X x)) (all_weights X v) ?_ ?_ ?_
    · intro a x hx
      have h : X x ∈ X.maxGenEigenspace a :=
        End.mapsTo_maxGenEigenspace_of_comm (Commute.refl X) a hx
      rw [partner, spectral_on _ _ _ _ h, spectral_on _ _ _ _ hx, map_smul]
    · simp
    · intro x y hx hy
      simp only [map_add, hx, hy]
  exact (Commute.refl X).mul_left e

omit [FiniteDimensional ℂ V] in
lemma on_eigen (a : ℂ) (v : V) (hv : v ∈ X.eigenspace a) :
    (X * partner X) v = (a * conj a) • v := by
  rw [mul_apply_eq_comp, partner, spectral_on X _ a v (End.eigenspace_le_maxGenEigenspace hv),
    map_smul, End.mem_eigenspace_iff.mp hv, smul_smul, mul_comm]

lemma positive {b : ℂ} (hb : (X * partner X).HasEigenvalue b) : 0 ≤ b.re := by
  let S := (X * partner X).eigenspace b
  have hs : ∀ v ∈ S, X v ∈ S := by
    intro v hv
    rw [show S = _ from rfl, End.mem_eigenspace_iff]
    rw [← mul_apply_eq_comp, (comm X).eq, mul_apply_eq_comp, End.mem_eigenspace_iff.mp hv, map_smul]
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hb
  obtain ⟨a,ha⟩ := End.exists_eigenvalue (X.restrict hs)
  obtain ⟨u, hu, hne⟩ := ha.exists_hasEigenvector
  have hu' : u.val ∈ X.eigenspace a :=
    End.mem_eigenspace_iff.mpr (congrArg Subtype.val (End.mem_eigenspace_iff.mp hu))
  have e := (End.mem_eigenspace_iff.mp u.property).symm.trans (on_eigen a u.val hu')
  have eb : b = a * conj a := smul_left_injective ℂ (show u.val ≠ 0 from
    fun h => hne (Subtype.ext h)) e
  rw [eb, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

lemma nonneg_sum (s : Multiset ℂ) (h : ∀ z ∈ s, 0 ≤ z.re) : 0 ≤ s.sum.re := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Complex.add_re]
    exact add_nonneg (h a (by simp)) (ih fun z hz => h z (by simp [hz]))

lemma zero_eigen (ht : LinearMap.trace ℂ V (X * partner X) = 0)
    (a : ℂ) (ha : X.HasEigenvalue a) : a = 0 := by
  let Y := X * partner X
  have root (b : ℂ) : b ∈ Y.charpoly.roots ↔ Y.HasEigenvalue b := by
    rw [Polynomial.mem_roots Y.charpoly_monic.ne_zero, End.hasEigenvalue_iff_isRoot_charpoly]
  obtain ⟨v,hv,hne⟩ := ha.exists_hasEigenvector
  have h : a * conj a ∈ Y.charpoly.roots := by
    apply (root _).mpr
    intro hbot
    have he : v ∈ Y.eigenspace (a * conj a) := End.mem_eigenspace_iff.mpr (on_eigen a v hv)
    change Y.eigenspace (a * conj a) = ⊥ at hbot
    rw [hbot] at he
    exact hne he
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem h
  have hn := nonneg_sum s fun z hz => positive ((root z).mp (by rw [hs]; simp [hz]))
  rw [End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits Y.charpoly), hs,
    Multiset.sum_cons, Complex.mul_conj] at ht
  have he := congrArg Complex.re ht
  rw [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at he
  exact Complex.normSq_eq_zero.mp (le_antisymm (by linarith) (Complex.normSq_nonneg _))

theorem nil_of_trace (ht : LinearMap.trace ℂ V (X * partner X) = 0) : IsNilpotent X := by
  have h : (⨆ a, X.maxGenEigenspace a) ≤ X.maxGenEigenspace 0 := by
    refine iSup_le fun a v hv => ?_
    by_cases ha : X.HasEigenvalue a
    · rwa [← zero_eigen ht a ha]
    have hker : X.eigenspace a = ⊥ := not_ne_iff.mp ha
    rw [End.mem_maxGenEigenspace] at hv
    obtain ⟨n,hn⟩ := hv
    have he : v = 0 := by
      induction n with
      | zero => simpa using hn
      | succ n ih =>
        apply ih
        rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, sub_eq_zero] at hn
        have hm := End.mem_eigenspace_iff.mpr (show X _ = a • _ from hn)
        rw [hker] at hm
        exact hm
    rw [he]
    exact Submodule.zero_mem _
  apply End.isNilpotent_iff_of_finite.mpr
  intro v
  simpa using (End.mem_maxGenEigenspace X 0 v).mp (h (all_weights X v))


end GRMirror
end
end SourcePartner

section SourceEntries
open Module ComplexConjugate
noncomputable section
namespace GRMirror
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {X : End ℂ V} {U : ℂ → End ℂ V}

theorem entries (h : Flow X U) (l : End ℂ V →ₗ[ℂ] ℂ) (t : ℂ) :
    (fun w => l (U w)) ∈ E ∧ ev t (fun w => l (U w)) = l (reflected X t) := by
  let b := Module.finBasis ℂ V
  let L := fun i => l.comp (LinearMap.smulRightₗ (M := V) (b.coord i))
  have expand (A : End ℂ V) : l A = ∑ i, L i (A (b i)) := by
    have ha : A = ∑ i, (b.coord i).smulRight (A (b i)) := by
      ext x
      rw [LinearMap.sum_apply]
      simpa only [map_sum, map_smul, LinearMap.smulRight_apply, Basis.coord_apply]
        using (congrArg A (b.sum_repr x)).symm
    exact (congrArg l ha).trans (map_sum l _ _)
  have e : (fun w => l (U w)) = ∑ i, fun w => L i (U w (b i)) := by
    funext w
    rw [Finset.sum_apply, expand]
  rw [e, map_sum, expand]
  exact ⟨Submodule.sum_mem _ (fun i _ => (coefficients h (L i) (b i) t).1),
    Finset.sum_congr rfl fun i _ => (coefficients h (L i) (b i) t).2⟩

lemma reflect_add (X : End ℂ V) (z w : ℂ) :
    reflected X (z+w) = reflected X z * reflected X w := by
  ext v
  refine Submodule.iSup_induction X.maxGenEigenspace
    (motive := fun x => reflected X (z+w) x = reflected X z (reflected X w x))
    (all_weights X v) ?_ ?_ ?_
  · intro a x hx
    simp only [reflected, spectral_on X _ a x hx, map_smul, smul_smul, mul_add, Complex.exp_add]
    rw [mul_comm]
  · simp
  · intro x y hx hy
    simp only [map_add, hx, hy]

def unit (X : End ℂ V) (t : ℂ) : (End ℂ V)ˣ :=
  ⟨reflected X t, reflected X (-t), by rw [← reflect_add, add_neg_cancel, (reflected_flow X).1],
    by rw [← reflect_add, neg_add_cancel, (reflected_flow X).1]⟩

omit [FiniteDimensional ℂ V] in
lemma flip {a : ℂ} {v : V} (hv : v ∈ X.maxGenEigenspace a) :
    v ∈ (-X).maxGenEigenspace (-a) := by
  rw [End.mem_maxGenEigenspace] at hv ⊢
  obtain ⟨n,hn⟩ := hv
  refine ⟨n, ?_⟩
  rw [neg_smul, show -X - -(a • (1 : End ℂ V)) = -(X - a • 1) by abel]
  by_cases he : Even n
  · rw [he.neg_pow, hn]
  · rw [(Nat.not_even_iff_odd.mp he).neg_pow, LinearMap.neg_apply, hn, neg_zero]

theorem reflect_neg (X : End ℂ V) (t : ℂ) : reflected (-X) t = reflected X (-t) := by
  ext v
  refine Submodule.iSup_induction X.maxGenEigenspace
    (motive := fun x => reflected (-X) t x = reflected X (-t) x) (all_weights X v) ?_ ?_ ?_
  · intro a x hx
    simp [reflected, spectral_on X _ a x hx, spectral_on (-X) _ (-a) x (flip hx)]
  · simp
  · intro x y hx hy
    simp only [map_add, hx, hy]

omit [FiniteDimensional ℂ V] in
theorem flow_neg (h : Flow X U) : Flow (-X) (fun z => U (-z)) := by
  refine ⟨by simpa using h.1, fun l v z => ?_⟩
  simpa [Function.comp_def] using (h.2 l v (-z)).comp z (hasDerivAt_id' z).neg


end GRMirror
end
end SourceEntries

section SourceClosedMirror
open Module ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace GRMirror
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {X : End ℂ V} {U : ℂ → (End ℂ V)ˣ}

structure UnitFlow (X : End ℂ V) (U : ℂ → (End ℂ V)ˣ) : Prop where
  flow : Flow X (fun z => (U z).val)
  inv : ∀ z, (U z)⁻¹ = U (-z)

theorem unit_flow (X : End ℂ V) : UnitFlow (partner X) (unit X) :=
  ⟨reflected_flow X, fun _ => Units.ext rfl⟩

theorem evaluate (h : UnitFlow X U) (t : ℂ) (q : TuplePolynomial (End ℂ V) 1) :
    ev t (fun z => tupleEval q (fun _ => U z)) = tupleEval q (fun _ => unit X t) := by
  let x := fun (b : Fin 1 × Bool × (End ℂ V →ₗ[ℂ] ℂ)) (z : ℂ) =>
    b.2.2 (if b.2.1 then (U z).val else ((U z)⁻¹).val)
  have he (b) : x b ∈ E ∧ ev t (x b) =
      b.2.2 (if b.2.1 then (unit X t).val else ((unit X t)⁻¹).val) := by
    obtain ⟨i, b, l⟩ := b
    cases b
    · have eq : ((unit X t)⁻¹).val = reflected X (-t) := rfl
      simpa only [x, Bool.false_eq_true, ite_false, h.inv, reflect_neg, eq] using
        entries (flow_neg h.flow) l t
    · exact entries h.flow l t
  exact (polynomial x (fun b => (he b).1) t q).2.trans
    (congrArg (fun y => MvPolynomial.eval y q) (funext fun b => (he b).2))

theorem closed {K : Subgroup (End ℂ V)ˣ} (hk : UnitClosed K)
    (h : UnitFlow X U) (hu : ∀ z, U z ∈ K) (t : ℂ) : unit X t ∈ K := by
  apply hk
  intro q hq
  rw [← evaluate h, show (fun z => tupleEval q (fun _ => U z)) = 0 from
    funext fun z => hq _ (hu z), map_zero]

def directions (K : Subgroup (End ℂ V)ˣ) : Set (End ℂ V) :=
  { X | ∃ U, UnitFlow X U ∧ ∀ z, U z ∈ K }

theorem radical_nil {K : Subgroup (End ℂ V)ˣ} (hk : UnitClosed K)
    (hx : X ∈ directions K)
    (ht : ∀ Y ∈ directions K, LinearMap.trace ℂ V (X * Y) = 0) : IsNilpotent X := by
  obtain ⟨U,h,hu⟩ := hx
  exact nil_of_trace (ht _ ⟨unit X,unit_flow X,closed hk h hu⟩)


end GRMirror
end
end SourceClosedMirror

section SourceJointMirror
open Module ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace GRMirror
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
variable {X : End ℂ V} {Y : End ℂ W}

theorem nil_partner (h : IsNilpotent X) : partner X = 0 := by
  obtain ⟨n,hn⟩ := h
  ext v
  refine Submodule.iSup_induction X.maxGenEigenspace (motive := fun x => partner X x = 0)
    (all_weights X v) ?_ (map_zero _) ?_
  · intro a x hx
    by_cases ha : X.HasEigenvalue a
    · have he := ha.pow n
      rw [hn] at he
      obtain ⟨u,hu,hu0⟩ := he.exists_hasEigenvector
      have e : a ^ n • u = 0 := (End.mem_eigenspace_iff.mp hu).symm
      have haz := eq_zero_of_pow_eq_zero (smul_eq_zero.mp e |>.resolve_right hu0)
      rw [partner, spectral_on X _ a x hx, haz, map_zero, zero_smul]
    have hker : X.eigenspace a = ⊥ := not_ne_iff.mp ha
    rw [End.mem_maxGenEigenspace] at hx
    obtain ⟨m,hm⟩ := hx
    have he : x = 0 := by
      induction m with
      | zero => simpa using hm
      | succ m ih =>
        apply ih
        rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, sub_eq_zero] at hm
        have hu := End.mem_eigenspace_iff.mpr (show X _ = a • _ from hm)
        rw [hker] at hu
        exact hu
    rw [he, map_zero]
  · intro x y hx hy
    rw [map_add,hx,hy,zero_add]

def RegularGraph (K : Subgroup (End ℂ V)ˣ) (ρ : K → End ℂ W) : Prop :=
  ∀ (l : W →ₗ[ℂ] ℂ) (v : W), ∃ q : TuplePolynomial (End ℂ V) 1,
    ∀ g : K, l (ρ g v) = tupleEval q (fun _ => g.val)

def joint (K : Subgroup (End ℂ V)ˣ) (ρ : K → End ℂ W) (A : End ℂ V) (B : End ℂ W) : Prop :=
  ∃ U : ℂ → K, UnitFlow A (fun z => (U z).val) ∧ Flow B (fun z => ρ (U z))

variable {K : Subgroup (End ℂ V)ˣ} {ρ : K → End ℂ W}

theorem joint_partner (hk : UnitClosed K) (hr : RegularGraph K ρ)
    (h : joint K ρ X Y) : joint K ρ (partner X) (partner Y) := by
  obtain ⟨U,hu,hy⟩ := h
  let R := fun t => (⟨unit X t,closed hk hu (fun z => (U z).property) t⟩ : K)
  refine ⟨R,unit_flow X,?_⟩
  have e : (fun z => ρ (R z)) = reflected Y := by
    funext z
    ext v
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro l
    obtain ⟨q,hq⟩ := hr l v
    rw [map_sub, sub_eq_zero, ← (coefficients hy l v z).2, hq]
    simp only [hq]
    exact (evaluate hu z q).symm
  rw [e]
  exact reflected_flow Y

theorem joint_nil (hk : UnitClosed K) (hr : RegularGraph K ρ)
    (h : joint K ρ X Y)
    (ht : ∀ A B, joint K ρ A B → LinearMap.trace ℂ W (Y * B) = 0)
    (ho : ∀ A, joint K ρ A 0 → LinearMap.trace ℂ V (X * A) = 0) :
    IsNilpotent X ∧ IsNilpotent Y := by
  have hp := joint_partner hk hr h
  have hn := nil_of_trace (ht _ _ hp)
  rw [nil_partner hn] at hp
  exact ⟨nil_of_trace (ho _ hp),hn⟩


end GRMirror
end
end SourceJointMirror

section SourceLifting
open Module
noncomputable section
namespace GRMirror
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

def pair (S : Submodule ℂ (End ℂ V)) (X : End ℂ V) : Dual ℂ S :=
  ((LinearMap.trace ℂ V).comp (LinearMap.mulLeft ℂ X)).domRestrict S

lemma choose_orthogonal (S : Submodule ℂ (End ℂ V))
    (hs : ∀ X ∈ S, (∀ Z ∈ S, LinearMap.trace ℂ V (X * Z) = 0) → X = 0)
    (A : End ℂ V) : ∃ X ∈ S, ∀ Z ∈ S, LinearMap.trace ℂ V ((A-X)*Z) = 0 := by
  let f : S →ₗ[ℂ] Dual ℂ S := {
    toFun := fun x => pair S x.val
    map_add' := by
      intro x y
      ext z
      change LinearMap.trace ℂ V ((x.val + y.val) * z.val) = _
      rw [add_mul, map_add]
      rfl
    map_smul' := by
      intro c x
      ext z
      change LinearMap.trace ℂ V ((c • x.val) * z.val) = _
      rw [smul_mul_assoc, map_smul]
      rfl }
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro x hx
    have h : f x = 0 := hx
    exact show x = 0 from Subtype.ext (hs x.val x.property
      fun z hz => LinearMap.congr_fun h ⟨z,hz⟩)
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℂ) (V := S)).symm).mp hi
  obtain ⟨x,hx⟩ := sur (pair S A)
  refine ⟨x.val,x.property,fun z hz => ?_⟩
  rw [sub_mul,map_sub,sub_eq_zero]
  exact (LinearMap.congr_fun hx ⟨z,hz⟩).symm

variable {K : Subgroup (End ℂ V)ˣ} {ρ : K → End ℂ W}
open ResearchSupport.Defs.Ramanujan.C3

theorem lift_nil (hk : UnitClosed K) (hr : RegularGraph K ρ)
    (L : Submodule ℂ (End ℂ V)) (d : End ℂ V →ₗ[ℂ] End ℂ W)
    (hj : ∀ X Y, joint K ρ X Y ↔ X ∈ L ∧ d X = Y)
    (hs : ∀ X ∈ L ⊓ LinearMap.ker d, (∀ Z ∈ L ⊓ LinearMap.ker d,
        LinearMap.trace ℂ V (X * Z) = 0) → X = 0)
    (A : End ℂ V) (ha : A ∈ L)
    (ht : ∀ Z ∈ L, LinearMap.trace ℂ W (d A * d Z) = 0) :
    ∃ X ∈ L, d X = d A ∧ IsNilpotent X ∧
      ∀ Z ∈ L ⊓ LinearMap.ker d, LinearMap.trace ℂ V (X * Z) = 0 := by
  obtain ⟨B,hb,ho⟩ := choose_orthogonal _ hs A
  have hx := L.sub_mem ha hb.1
  have he : d (A - B) = d A := by rw [map_sub,LinearMap.mem_ker.mp hb.2,sub_zero]
  refine ⟨A-B,hx,he,?_,ho⟩
  refine (joint_nil hk hr ((hj _ _).mpr ⟨hx,he⟩) ?_ ?_).1
  · intro Z Y hz
    obtain ⟨hl,rfl⟩ := (hj _ _).mp hz
    exact ht Z hl
  · intro Z hz
    exact ho Z ((hj _ _).mp hz)


end GRMirror
end
end SourceLifting

section SourceFaithful
open Module ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace GRMirror
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

def orth {M : Type} [AddCommGroup M] [Module ℂ M] (S : Submodule ℂ M)
    (d : M →ₗ[ℂ] End ℂ V) : Submodule ℂ M where
  carrier := { x | ∀ z ∈ S, LinearMap.trace ℂ V (d x * d z) = 0 }
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy z hz
    rw [map_add,add_mul,map_add,hx z hz,hy z hz,add_zero]
  smul_mem' := by
    intro c x hx z hz
    rw [map_smul,smul_mul_assoc,map_smul,hx z hz,smul_zero]

variable {K : Subgroup (End ℂ V)ˣ} {ρ : K → End ℂ W}
    {L : Submodule ℂ (End ℂ V)} {d : End ℂ V →ₗ[ℂ] End ℂ W}

def act (g : K) (X : End ℂ V) := g.val.val * X * (g.val⁻¹).val

def stable (K : Subgroup (End ℂ V)ˣ) (S : Submodule ℂ (End ℂ V)) : Prop :=
  ∀ g : K, ∀ X ∈ S, act g X ∈ S

def reduced (K : Subgroup (End ℂ V)ˣ) (L : Submodule ℂ (End ℂ V)) : Prop :=
  ∀ S : Submodule ℂ (End ℂ V), S ≤ L → stable K S → (∀ X ∈ S, IsNilpotent X) →
    ∀ X ∈ S, X = 0

omit [FiniteDimensional ℂ V] in
lemma inf_stable {S T : Submodule ℂ (End ℂ V)} (h : stable K S) (k : stable K T) :
    stable K (S ⊓ T) := fun g x hx => ⟨h g x hx.1,k g x hx.2⟩

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
lemma orth_stable (hl : stable K L) {S : Submodule ℂ (End ℂ V)} (h : stable K S)
    (hd : ∀ g : K, ∀ X ∈ L, ∀ Z ∈ L, LinearMap.trace ℂ W (d (act g X) * d Z) =
      LinearMap.trace ℂ W (d X * d (act g⁻¹ Z))) (hs : S ≤ L) : stable K (L ⊓ orth S d) := by
  intro g X hx
  refine ⟨hl g X hx.1, ?_⟩
  intro Z hz
  rw [hd g X hx.1 Z (hs hz)]
  exact hx.2 _ (h g⁻¹ Z hz)

omit [FiniteDimensional ℂ V] in
lemma trace_act (g : K) (X Z : End ℂ V) :
    LinearMap.trace ℂ V (act g X * Z) = LinearMap.trace ℂ V (X * act g⁻¹ Z) := by
  change LinearMap.trace ℂ V (g.val.val * X * (g.val⁻¹).val * Z) =
    LinearMap.trace ℂ V (X * ((g.val⁻¹).val * Z * ((g.val⁻¹)⁻¹).val))
  rw [inv_inv, mul_assoc g.val.val X, mul_assoc g.val.val, LinearMap.trace_mul_comm]
  simp only [mul_assoc]

theorem faithful (hk : UnitClosed K) (hr : RegularGraph K ρ)
    (hj : ∀ X Y, joint K ρ X Y ↔ X ∈ L ∧ d X = Y)
    (hl : stable K L) (hs : stable K (L ⊓ LinearMap.ker d)) (red : reduced K L)
    (hd : ∀ g : K, ∀ X ∈ L, ∀ Z ∈ L, LinearMap.trace ℂ W (d (act g X) * d Z) =
      LinearMap.trace ℂ W (d X * d (act g⁻¹ Z)))
    (A : End ℂ V) (ha : A ∈ L)
    (ht : ∀ Z ∈ L, LinearMap.trace ℂ W (d A * d Z) = 0) : d A = 0 := by
  let S := L ⊓ LinearMap.ker d
  let P := orth S (LinearMap.id : End ℂ V →ₗ[ℂ] End ℂ V)
  have hp : stable K P := by
    intro g x hx z hz
    change LinearMap.trace ℂ V (act g x * z) = 0
    rw [trace_act]
    exact hx _ (hs g⁻¹ z hz)
  have ns : ∀ X ∈ S, (∀ Z ∈ S, LinearMap.trace ℂ V (X * Z) = 0) → X = 0 := by
    intro X hx ho
    refine red (S ⊓ P) (fun _ h => h.1.1) (inf_stable hs hp) ?_ X ⟨hx,ho⟩
    intro B hb
    exact (joint_nil hk hr ((hj B 0).mpr hb.1) (by simp)
      (fun Z hz => hb.2 Z ((hj Z 0).mp hz))).1
  obtain ⟨X,hx,he,_,ho⟩ := lift_nil hk hr L d hj ns A ha ht
  have z : X = 0 := by
    refine red ((L ⊓ orth L d) ⊓ P) (fun _ h => h.1.1)
      (inf_stable (orth_stable hl hl hd le_rfl) hp) ?_ X ⟨⟨hx,?_⟩,ho⟩
    · intro B hb
      refine (joint_nil hk hr ((hj B (d B)).mpr ⟨hb.1.1,rfl⟩) ?_
        (fun Z hz => hb.2 Z ((hj Z 0).mp hz))).1
      intro Z Y h
      obtain ⟨hz,rfl⟩ := (hj _ _).mp h
      exact hb.1.2 Z hz
    · intro Z hz
      rw [he]
      exact ht Z hz
  rw [← he,z,map_zero]


end GRMirror
end
end SourceFaithful

section SourceLower
open Module LieModule
noncomputable section
namespace GRMirror
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {X : End ℂ V} {U : ℂ → End ℂ V}

lemma constant_coeff (h : Flow X U) (l : V →ₗ[ℂ] ℂ) (v : V) (n : ℕ)
    (hn : (X^n) v = 0) (hl : ∀ i : ℕ, l ((X^(i+1)) v) = 0) (t : ℂ) :
    l (U t v) = l v := by
  induction n generalizing v t with
  | zero =>
    simp at hn
    simp [hn]
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp] at hn
    have hv : ∀ z, l (U z (X v)) = 0 := by
      intro z
      rw [ih _ hn (fun i => by simpa only [pow_succ X (i+1),mul_apply_eq_comp] using hl (i+1)) z]
      simpa using hl 0
    have e := is_const_of_deriv_eq_zero (f := fun z => l (U z v))
      (fun z => (h.2 l v z).differentiableAt)
      (fun z => (h.2 l v z).deriv.trans (hv z)) t 0
    simpa [h.1] using e

attribute [local instance 100] LieRing.ofAssociativeRing
variable (S : LieSubalgebra ℂ (End ℂ V))
abbrev series (i : ℕ) := lowerCentralSeries ℂ S V i
def lowers (g : (End ℂ V)ˣ) : Prop :=
  ∀ i v, v ∈ series S i → g.val v - v ∈ series S (i+1)

lemma step (hx : X ∈ S) (i : ℕ) (v : V) (hv : v ∈ series S i) :
    X v ∈ series S (i+1) := by
  rw [series, lowerCentralSeries_succ]
  exact LieSubmodule.lie_mem_lie (x := (⟨X,hx⟩ : S)) (I := ⊤) (by trivial) hv

lemma unit_lowers {u : ℂ → (End ℂ V)ˣ} (h : UnitFlow X u) (hx : X ∈ S)
    (hn : IsNilpotent X) (t : ℂ) : lowers S (u t) := by
  intro i v hv
  let P := (series S (i+1)).toSubmodule
  change (u t).val v - v ∈ P
  by_contra he
  obtain ⟨l,hl,hp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem he inferInstance
  obtain ⟨n,hn⟩ := hn
  apply hl
  rw [map_sub,sub_eq_zero]
  refine constant_coeff h.flow l v n (by rw [hn]; rfl) ?_ t
  intro j
  have mem : (X^(j+1)) v ∈ P := by
    induction j with
    | zero => rw [zero_add,pow_one]; exact step S hx i v hv
    | succ j ih =>
      rw [pow_succ',mul_apply_eq_comp]
      exact (antitone_lowerCentralSeries ℂ S V (Nat.le_succ (i+1)))
        (step S hx (i+1) _ ih)
  have z := Submodule.mem_map_of_mem (f := l) mem
  rw [hp] at z
  exact z

lemma lowers_mul {a b : (End ℂ V)ˣ} (ha : lowers S a) (hb : lowers S b) :
    lowers S (a*b) := by
  intro i v hv
  have hu := hb i v hv
  have hw := antitone_lowerCentralSeries ℂ S V (Nat.le_succ i) hu
  have hz : b.val v ∈ series S i := by simpa using (series S i).add_mem hw hv
  change a.val (b.val v) - v ∈ _
  simpa using (series S (i+1)).add_mem (ha i _ hz) hu

lemma lowers_nil (hn : LieModule.IsNilpotent S V) {a : (End ℂ V)ˣ} (ha : lowers S a) :
    IsNilpotent (a.val - 1) := by
  obtain ⟨n,hn⟩ := (LieModule.isNilpotent_iff ℂ S V).mp hn
  refine ⟨n, ?_⟩
  ext v
  have h (i : ℕ) : ((a.val-1)^i) v ∈ series S i := by
    induction i with
    | zero => rw [series,lowerCentralSeries_zero]; trivial
    | succ i ih =>
      rw [pow_succ',mul_apply_eq_comp]
      exact ha i _ ih
  have z := h n
  rw [series,hn,LieSubmodule.mem_bot] at z
  exact z

lemma both_lowers {s : Set (End ℂ V)ˣ}
    (hs : ∀ a ∈ s, lowers S a ∧ lowers S a⁻¹) {b : (End ℂ V)ˣ}
    (hb : b ∈ Subgroup.closure s) : lowers S b ∧ lowers S b⁻¹ := by
  induction hb using Subgroup.closure_induction with
  | mem a ha => exact hs a ha
  | one =>
    have h : lowers S 1 := by
      intro i v _
      change v-v ∈ _
      rw [sub_self]
      exact LieSubmodule.zero_mem _
    rw [inv_one]
    exact ⟨h,h⟩
  | mul a b _ _ ha hb =>
    rw [mul_inv_rev]
    exact ⟨lowers_mul S ha.1 hb.1,lowers_mul S hb.2 ha.2⟩
  | inv a _ ha =>
    rw [inv_inv]
    exact ⟨ha.2,ha.1⟩


end GRMirror
end
end SourceLower

section SourceNormal
open Module GRPoint
noncomputable section
namespace GRMirror
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {X : End ℂ V} {U : ℂ → (End ℂ V)ˣ} {K : Subgroup (End ℂ V)ˣ}
attribute [local instance 100] LieRing.ofAssociativeRing

lemma conjugate (g : K) (h : UnitFlow X U) :
    UnitFlow (act g X) (fun z => g.val * U z * g.val⁻¹) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · have e : U 0 = 1 := Units.ext h.flow.1
    simp [e]
  · intro l v z
    have he := h.flow.2 (l.comp g.val.val) ((g.val⁻¹).val v) z
    have cancel (x : V) : (g.val⁻¹).val (g.val.val x) = x := by
      rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
    simpa only [act, Units.val_mul,mul_apply_eq_comp, LinearMap.comp_apply, cancel] using he
  · intro z
    simp [h.inv, mul_assoc]

lemma flow_zero (h : UnitFlow X U) (hu : ∀ z, U z = 1) : X = 0 := by
  ext v
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  have hd := h.flow.2 l v 0
  simp only [hu, Units.val_one, one_apply_eq_self] at hd
  simpa using hd.unique (hasDerivAt_const (0 : ℂ) (l v))

variable (K) (S : LieSubalgebra ℂ (End ℂ V))
def generators : Set (End ℂ V)ˣ :=
  { a | ∃ X ∈ S, ∃ u : ℂ → (End ℂ V)ˣ, UnitFlow X u ∧ (∀ z, u z ∈ K) ∧ ∃ t, u t = a }

theorem normal (hs : stable K S.toSubmodule) :
    normalPart (Subgroup.closure (generators K S)) K := by
  constructor
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨_,_,_,_,hu,t,rfl⟩
    exact hu t
  intro g hg a ha
  let f := MulAut.conj g
  suffices Subgroup.closure (generators K S) ≤
      (Subgroup.closure (generators K S)).comap f.toMonoidHom from this ha
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨X,hx,u,hu,hk,t,rfl⟩
  change g * u t * g⁻¹ ∈ Subgroup.closure _
  exact Subgroup.subset_closure ⟨act (⟨g,hg⟩ : K) X,hs ⟨g,hg⟩ X hx,_,
    conjugate ⟨g,hg⟩ hu,fun z => K.mul_mem (K.mul_mem hg (hk z)) (K.inv_mem hg),t,rfl⟩

variable [FiniteDimensional ℂ V]
theorem unipotent (hn : ∀ X ∈ S, IsNilpotent X) :
    unipotentPart (Subgroup.closure (generators K S)) := by
  have he : LieModule.IsNilpotent S V :=
    (LieModule.isNilpotent_iff_forall (R := ℂ)).mpr fun x => hn x.val x.property
  intro a ha
  apply lowers_nil S he
  refine (both_lowers S ?_ ha).1
  rintro _ ⟨X,hx,u,hu,_,t,rfl⟩
  rw [hu.inv]
  exact ⟨unit_lowers S hu hx (hn _ hx) t, unit_lowers S hu hx (hn _ hx) (-t)⟩


end GRMirror
end
end SourceNormal

section SourceReduction
open Module GRPoint
noncomputable section
namespace GRMirror
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {X : End ℂ V} {U : ℂ → (End ℂ V)ˣ} {K : Subgroup (End ℂ V)ˣ}
attribute [local instance 100] LieRing.ofAssociativeRing

lemma scalar_derivative {F : ℂ → End ℂ V} (h : Flow X F) (l : End ℂ V →ₗ[ℂ] ℂ) :
    HasDerivAt (fun z => l (F z)) (l X) 0 := by
  let b := Module.finBasis ℂ V
  let L := fun i => l.comp (LinearMap.smulRightₗ (M := V) (b.coord i))
  have expand (A : End ℂ V) : l A = ∑ i, L i (A (b i)) := by
    have ha : A = ∑ i, (b.coord i).smulRight (A (b i)) := by
      ext x
      rw [LinearMap.sum_apply]
      simpa only [map_sum, map_smul, LinearMap.smulRight_apply, Basis.coord_apply]
        using (congrArg A (b.sum_repr x)).symm
    exact (congrArg l ha).trans (map_sum l _ _)
  simp only [expand]
  exact HasDerivAt.fun_sum fun i _ => by simpa only [h.1,one_apply_eq_self] using h.2 (L i) (b i) 0

lemma bracket_derivative (h : UnitFlow X U) (Y : End ℂ V) (l : End ℂ V →ₗ[ℂ] ℂ) :
    HasDerivAt (fun z => l ((U z).val * Y * ((U z)⁻¹).val)) (l (X*Y-Y*X)) 0 := by
  let b := Module.finBasis ℂ (End ℂ V)
  let L := fun i => l.comp (LinearMap.mulLeft ℂ (b i * Y))
  have expand (A B : End ℂ V) : l (A * Y * B) = ∑ i, b.coord i A * L i B := by
    conv_lhs => rw [← b.sum_repr A, Finset.sum_mul, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_mul_assoc,smul_mul_assoc,map_smul]
    rfl
  have e : l (X*Y-Y*X) = l (X*Y*1) + l (1*Y*(-X)) := by simp [sub_eq_add_neg]
  rw [e,expand,expand,← Finset.sum_add_distrib]
  simp only [h.inv,expand]
  apply HasDerivAt.fun_sum
  intro i _
  have hu : (U 0).val = 1 := h.flow.1
  simpa only [neg_zero,hu,add_comm] using
    (scalar_derivative h.flow (b.coord i)).fun_mul (scalar_derivative (flow_neg h.flow) (L i))

theorem bracket {S : Submodule ℂ (End ℂ V)} (hs : stable K S)
    (hx : X ∈ directions K) (Y : End ℂ V) (hy : Y ∈ S) : X*Y-Y*X ∈ S := by
  obtain ⟨u,hu,hk⟩ := hx
  by_contra he
  obtain ⟨l,hl,hp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem he inferInstance
  have hd := bracket_derivative hu Y l
  have e : (fun z => l ((u z).val * Y * ((u z)⁻¹).val)) = fun _ => 0 := by
    funext z
    have hz := Submodule.mem_map_of_mem (f := l) (hs ⟨u z,hk z⟩ Y hy)
    rw [hp] at hz
    exact hz
  rw [e] at hd
  exact hl (hd.unique (hasDerivAt_const (0 : ℂ) (0 : ℂ)))

theorem group_reduced (red : ∀ H, normalPart H K → unipotentPart H → H = ⊥)
    {L : Submodule ℂ (End ℂ V)} (hl : ∀ X ∈ L, X ∈ directions K) : reduced K L := by
  intro S hle hs hn X hx
  let T : LieSubalgebra ℂ (End ℂ V) :=
    { S with lie_mem' := fun {x y} h k => bracket hs (hl _ (hle h)) y k }
  have e := red _ (normal K T hs) (unipotent K T hn)
  obtain ⟨u,hu,hk⟩ := hl X (hle hx)
  apply flow_zero hu
  intro z
  have hm : u z ∈ Subgroup.closure (generators K T) :=
    Subgroup.subset_closure ⟨X,hx,u,hu,hk,z,rfl⟩
  rw [e] at hm
  exact hm


end GRMirror
end
end SourceReduction

section SourceDetect
open Module GRPoint ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace GRMirror
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {K : Subgroup (End ℂ V)ˣ} {L : Submodule ℂ (End ℂ V)}
    {d : End ℂ V →ₗ[ℂ] End ℂ W}

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
lemma joint_conj (ρ : K →* End ℂ W) (g : K) {X : End ℂ V} {Y : End ℂ W}
    (h : joint K ρ X Y) : joint K ρ (act g X) (ρ g * Y * ρ g⁻¹) := by
  obtain ⟨U,hu,hy⟩ := h
  refine ⟨fun z => g * U z * g⁻¹,conjugate g hu,?_,?_⟩
  · have e : ρ (U 0) = 1 := hy.1
    change ρ (g * U 0 * g⁻¹) = 1
    rw [map_mul,map_mul,e,mul_one,← map_mul,mul_inv_cancel,map_one]
  intro l v z
  have cancel (x : W) : ρ g⁻¹ (ρ g x) = x := by
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel,map_one,one_apply_eq_self]
  simpa only [map_mul, mul_apply_eq_comp, LinearMap.comp_apply, cancel] using
    hy.2 (l.comp (ρ g)) (ρ g⁻¹ v) z

theorem trace_detects (hk : UnitClosed K)
    (red : ∀ H, normalPart H K → unipotentPart H → H = ⊥)
    (ρ : K →* End ℂ W) (hr : RegularGraph K ρ)
    (hj : ∀ X Y, joint K ρ X Y ↔ X ∈ L ∧ d X = Y)
    (A : End ℂ V) (ha : A ∈ L)
    (ht : ∀ Z ∈ L, LinearMap.trace ℂ W (d A * d Z) = 0) : d A = 0 := by
  have hc (g : K) (X : End ℂ V) (hx : X ∈ L) :
      act g X ∈ L ∧ d (act g X) = ρ g * d X * ρ g⁻¹ :=
    (hj _ _).mp (joint_conj ρ g ((hj X (d X)).mpr ⟨hx,rfl⟩))
  have hl : stable K L := fun g X hx => (hc g X hx).1
  have hs : stable K (L ⊓ LinearMap.ker d) := by
    intro g X hx
    refine ⟨hl g X hx.1,LinearMap.mem_ker.mpr ?_⟩
    rw [(hc g X hx.1).2,LinearMap.mem_ker.mp hx.2,mul_zero,zero_mul]
  refine faithful hk hr hj hl hs (group_reduced red ?_) ?_ A ha ht
  · intro X hx
    obtain ⟨u,hu,_⟩ := (hj X (d X)).mpr ⟨hx,rfl⟩
    exact ⟨_,hu,fun z => (u z).property⟩
  · intro g X hx Z hz
    rw [(hc g X hx).2,(hc g⁻¹ Z hz).2,inv_inv,mul_assoc (ρ g) (d X),mul_assoc (ρ g),
      LinearMap.trace_mul_comm]
    simp only [mul_assoc]



end GRMirror
end
end SourceDetect




section SourceLinearJet
open Module ResearchSupport.Defs.Ramanujan.C3
open ResearchSupport.Defs.Ramanujan.C3.PolynomialFlow
noncomputable section
namespace GRMirror
variable {A : Type} [AddCommGroup A] [Module ℂ A]

lemma linear_jet (p : Test A) (a : A) :
    ∃ l : Dual ℂ A, ∀ (f : ℂ → A) (x : A), f 0 = a → Jet f 0 x →
      HasDerivAt (fun t => PolynomialFlow.read p (f t)) (l x) 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, fun f x _ _ => ?_⟩
    simpa [PolynomialFlow.read] using hasDerivAt_const (𝕜 := ℂ) 0 c
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    refine ⟨u+v, fun f x h k => ?_⟩
    simpa only [PolynomialFlow.read,map_add,LinearMap.add_apply] using
      (hu f x h k).fun_add (hv f x h k)
  | mul_X p l hp =>
    obtain ⟨u,hu⟩ := hp
    refine ⟨l a • u + PolynomialFlow.read p a • l, fun f x h k => ?_⟩
    simpa only [PolynomialFlow.read,map_mul,MvPolynomial.eval_X,LinearMap.add_apply,
      LinearMap.smul_apply,smul_eq_mul,h,mul_comm] using (hu f x h k).fun_mul (k l)

lemma line (a x : A) : Jet (fun z : ℂ => a + z • x) 0 x := by
  intro l
  simpa only [map_add,map_smul,smul_eq_mul,one_mul,zero_add] using
    (hasDerivAt_const (0 : ℂ) (l a)).fun_add ((hasDerivAt_id' (0 : ℂ)).mul_const (l x))

lemma span_along {B : Type} [AddCommGroup B] [Module ℂ B] {S : Set A} {T : Set B}
    (D : A → B →ₗ[ℂ] A)
    (h : ∀ a ∈ S, ∀ x ∈ T, ∃ f : ℂ → A, f 0 = a ∧ Jet f 0 (D a x) ∧ ∀ z, f z ∈ S)
    {x : B} (hx : x ∈ Submodule.span ℂ T) : Along S (fun a => D a x) := by
  intro a ha
  refine ⟨fun z => a + z • D a x,by simp,line _ _,?_⟩
  intro p hp
  obtain ⟨l,hl⟩ := linear_jet p a
  have e : Submodule.span ℂ T ≤ LinearMap.ker (l.comp (D a)) := by
    apply Submodule.span_le.mpr
    intro y hy
    obtain ⟨f,hf,hd,hs⟩ := h a ha y hy
    have he := hl f _ hf hd
    rw [show (fun t => PolynomialFlow.read p (f t)) = fun _ => 0 from
      funext fun t => hp _ (hs t)] at he
    exact he.unique (hasDerivAt_const (0 : ℂ) (0 : ℂ))
  have he : l (D a x) = 0 := e hx
  have hd := hl (fun z => a + z • D a x) _ (by simp) (line _ _)
  rwa [he] at hd

lemma jet_pair {B : Type} [AddCommGroup B] [Module ℂ B]
    {f : ℂ → A} {g : ℂ → B} {x : A} {y : B} {z : ℂ}
    (hf : Jet f z x) (hg : Jet g z y) : Jet (fun t => (f t,g t)) z (x,y) := by
  intro l
  have e (a : A) (b : B) : l (a,b) =
      l.comp (LinearMap.inl ℂ A B) a + l.comp (LinearMap.inr ℂ A B) b := by
    simp [← map_add]
  simp only [e]
  exact (hf _).fun_add (hg _)


end GRMirror
end
end SourceLinearJet

section SourcePairFlow
open Module ResearchSupport.Defs.Ramanujan.C3
open ResearchSupport.Defs.Ramanujan.C3.PolynomialFlow
noncomputable section
namespace GRMirror
variable {V : Type} [AddCommGroup V] [Module ℂ V]
abbrev MatPair (V : Type) [AddCommGroup V] [Module ℂ V] := End ℂ V × End ℂ V
def both (g : (End ℂ V)ˣ) : MatPair V := (g.val,(g⁻¹).val)
def fieldAt (a : MatPair V) : End ℂ V →ₗ[ℂ] MatPair V :=
  (LinearMap.mulLeft ℂ a.1).prod (-(LinearMap.mulRight ℂ a.2))

def tuples (p : TuplePolynomial (End ℂ V) 1) : Test (MatPair V) :=
  MvPolynomial.rename (fun b => if b.2.1 then b.2.2.comp (LinearMap.fst ℂ _ _)
    else b.2.2.comp (LinearMap.snd ℂ _ _)) p

theorem read_both (p : TuplePolynomial (End ℂ V) 1) (g : (End ℂ V)ˣ) :
    PolynomialFlow.read (tuples p) (both g) = tupleEval p (fun _ => g) := by
  unfold PolynomialFlow.read tuples tupleEval
  rw [MvPolynomial.eval_rename]
  apply congrArg (fun y => MvPolynomial.eval y p)
  funext b
  cases b with | mk i b => cases b with | mk j l => cases j <;> rfl

variable [FiniteDimensional ℂ V] {K : Subgroup (End ℂ V)ˣ}

theorem along {X : End ℂ V} (hx : X ∈ Submodule.span ℂ (directions K)) :
    Along (both '' (K : Set (End ℂ V)ˣ)) (fun a => fieldAt a X) := by
  refine span_along fieldAt ?_ hx
  rintro _ ⟨g,hg,rfl⟩ Y ⟨u,hu,hk⟩
  have e : u 0 = 1 := Units.ext hu.flow.1
  refine ⟨fun z => both (g*u z),by simp [e],?_,fun z => ⟨_,K.mul_mem hg (hk z),rfl⟩⟩
  have h1 : Jet (fun z => g.val * (u z).val) 0 (g.val * Y) := fun l =>
    scalar_derivative hu.flow (l.comp (LinearMap.mulLeft ℂ g.val))
  have h2 : Jet (fun z => (u (-z)).val * (g⁻¹).val) 0 (-(Y * (g⁻¹).val)) := by
    intro l
    have h := scalar_derivative (flow_neg hu.flow) (l.comp (LinearMap.mulRight ℂ (g⁻¹).val))
    simpa only [LinearMap.comp_apply,LinearMap.mulRight_apply,neg_mul] using h
  simp only [both,mul_inv_rev,hu.inv,Units.val_mul]
  exact jet_pair h1 h2

theorem in_group (hc : UnitClosed K) {X : End ℂ V}
    (hx : X ∈ Submodule.span ℂ (directions K))
    (u : ℂ → (End ℂ V)ˣ) (hu : u 0 = 1)
    (hd : ∀ z, Jet (fun t => both (u t)) z (fieldAt (both (u z)) X))
    (z : ℂ) : u z ∈ K := by
  let D : MatPair V →ₗ[ℂ] MatPair V :=
    ((LinearMap.mulRight ℂ X).comp (LinearMap.fst ℂ _ _)).prod
      (-((LinearMap.mulLeft ℂ X).comp (LinearMap.snd ℂ _ _)))
  apply hc
  intro q hq
  rw [← read_both]
  apply preserve (D := fun a => fieldAt a X)
    (fun l => ⟨MvPolynomial.X (l.comp D),fun _ => MvPolynomial.eval_X _⟩)
    (along hx) (fun t => both (u t)) ⟨1,K.one_mem,by rw [hu]⟩ hd
  rintro _ ⟨g,hg,rfl⟩
  rw [read_both]
  exact hq _ hg


end GRMirror
end
end SourcePairFlow

section SourceIntegrate
open Module ResearchSupport.Defs.Ramanujan.C3
open ResearchSupport.Defs.Ramanujan.C3.PolynomialFlow
noncomputable section
namespace GRMirror

theorem exponential {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (X : End ℂ V) :
    ∃ u : ℂ → (End ℂ V)ˣ, UnitFlow X u ∧ (∀ z t, u (z+t) = u z * u t) ∧
      ∀ z, Jet (fun t => both (u t)) z (fieldAt (both (u z)) X) := by
  refine ⟨exponentialUnit X,⟨⟨expLine_zero X,?_⟩,fun z => Units.ext rfl⟩,
    fun z t => Units.ext (expLine_add X z t),?_⟩
  · intro l v z
    exact expLine_jet X z (l.comp (LinearMap.applyₗ v))
  intro z
  have h : Jet (fun t => expLine X (-t)) z (-(X * expLine X (-z))) := by
    intro l
    have e : X * expLine X (-z) = expLine X (-z) * X := by
      have hc := ((Commute.refl (toOp X)).smul_right (-z)).exp_right
      exact congrArg ContinuousLinearMap.toLinearMap hc.eq
    rw [e]
    simpa [Function.comp_def] using (expLine_jet X (-z) l).comp z (hasDerivAt_id' z).neg
  exact jet_pair (expLine_jet X z) h

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {K : Subgroup (End ℂ V)ˣ}

theorem integrate (hc : UnitClosed K) {X : End ℂ V}
    (hx : X ∈ Submodule.span ℂ (directions K)) :
    ∃ u : ℂ → K, UnitFlow X (fun z => (u z).val) ∧ ∀ z t, u (z+t) = u z * u t := by
  let b := (Module.finBasis ℂ V).equivFun
  let _ := NormedAddCommGroup.induced V _ b b.injective
  let _ := NormedSpace.induced ℂ V _ b
  obtain ⟨u,hu,ha,hj⟩ := exponential X
  have hk := in_group hc hx u (Units.ext hu.flow.1) hj
  exact ⟨fun z => ⟨_,hk z⟩,hu,fun z t => Subtype.ext (ha z t)⟩

theorem linear_directions (hc : UnitClosed K) (X : End ℂ V) :
    X ∈ Submodule.span ℂ (directions K) ↔ X ∈ directions K := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  obtain ⟨u,hu,_⟩ := integrate hc h
  exact ⟨_,hu,fun z => (u z).property⟩


end GRMirror
end
end SourceIntegrate

section SourceDifferential
open Module ResearchSupport.Defs.Ramanujan.C3
open ResearchSupport.Defs.Ramanujan.C3.PolynomialFlow
noncomputable section
namespace GRMirror
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {K : Subgroup (End ℂ V)ˣ} {ρ : K →* End ℂ W}

omit [FiniteDimensional ℂ W] in
theorem coordinate (hr : RegularGraph K ρ) (l : Dual ℂ W) (v : W) :
    ∃ d : Dual ℂ (End ℂ V), ∀ X (u : ℂ → K), UnitFlow X (fun z => (u z).val) →
      HasDerivAt (fun z => l (ρ (u z) v)) (d X) 0 := by
  obtain ⟨q,hq⟩ := hr l v
  obtain ⟨m,hm⟩ := linear_jet (tuples q) (both 1)
  refine ⟨m.comp (LinearMap.id.prod (-LinearMap.id)),fun X u hu => ?_⟩
  have he : (u 0).val = 1 := Units.ext hu.flow.1
  have h : Jet (fun z => both (u z).val) 0 (X,-X) := by
    simp only [both,hu.inv]
    exact jet_pair (fun _ => scalar_derivative hu.flow _)
      (fun _ => scalar_derivative (flow_neg hu.flow) _)
  have hd := hm _ _ (by simp [he]) h
  simp only [hq]
  simp only [read_both] at hd
  exact hd

def Differential (ρ : K →* End ℂ W) (d : End ℂ V →ₗ[ℂ] End ℂ W) : Prop :=
  ∀ X (u : ℂ → K), UnitFlow X (fun z => (u z).val) →
    ∀ (l : Dual ℂ W) (v : W), HasDerivAt (fun z => l (ρ (u z) v)) (l (d X v)) 0

theorem differential (hr : RegularGraph K ρ) : ∃ d, Differential ρ d := by
  let b := Module.finBasis ℂ W
  have h (i j) := coordinate hr (b.coord i) (b j)
  choose f hf using h
  let d := ∑ i, ∑ j, (f i j).smulRight ((b.coord j).smulRight (b i))
  refine ⟨d, fun X u hu l v => ?_⟩
  have expand (A : End ℂ W) :
      l (A v) = ∑ i, ∑ j, b.coord i (A (b j)) * (b.coord j v * l (b i)) := by
    conv_lhs => rw [← b.sum_repr (A v),map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul]
    change b.coord i (A v) * _ = _
    conv_lhs => rw [← b.sum_repr v,map_sum,map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul,map_smul,smul_eq_mul,Basis.coord_apply]
    simp only [Basis.coord_apply]
    ring
  have he := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (hf i j X u hu).mul_const (b.coord j v * l (b i))
  simp only [← expand] at he
  simpa only [d,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,
    map_sum,map_smul,smul_eq_mul] using he


end GRMirror
end
end SourceDifferential

section SourceRegularTrace
open Module GRPoint ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace GRMirror
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {K : Subgroup (End ℂ V)ˣ} {ρ : K →* End ℂ W}
    {d : End ℂ V →ₗ[ℂ] End ℂ W}

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem image_flow (hd : Differential ρ d) (X : End ℂ V) (u : ℂ → K)
    (hu : UnitFlow X (fun z => (u z).val)) (ha : ∀ z t, u (z+t) = u z * u t) :
    Flow (d X) (fun z => ρ (u z)) := by
  have e : u 0 = 1 := Subtype.ext (Units.ext hu.flow.1)
  refine ⟨by simp [e],fun l v z => ?_⟩
  have h := hd X u hu (l.comp (ρ (u z))) v
  have h' : HasDerivAt (fun w => l (ρ (u (z+w)) v)) (l (ρ (u z) (d X v))) (z-z) := by
    simp only [ha,map_mul,mul_apply_eq_comp,sub_self]
    exact h
  simpa only [add_sub_cancel] using h'.comp_sub_const z z

theorem joint_iff (hc : UnitClosed K) (hd : Differential ρ d) (X : End ℂ V) (Y : End ℂ W) :
    joint K ρ X Y ↔ X ∈ Submodule.span ℂ (directions K) ∧ d X = Y := by
  constructor
  · rintro ⟨u,hu,hy⟩
    refine ⟨Submodule.subset_span ⟨_,hu,fun z => (u z).property⟩,?_⟩
    ext v
    rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro l
    rw [map_sub,sub_eq_zero]
    have h := hy.2 l v 0
    have e : ρ (u 0) = 1 := hy.1
    simp only [e,one_apply_eq_self] at h
    exact (hd X u hu l v).unique h
  · rintro ⟨hx,rfl⟩
    obtain ⟨u,hu,ha⟩ := integrate hc hx
    exact ⟨u,hu,image_flow hd X u hu ha⟩

theorem regular_trace (hc : UnitClosed K)
    (red : ∀ H, normalPart H K → unipotentPart H → H = ⊥)
    (ρ : K →* End ℂ W) (hr : RegularGraph K ρ) :
    ∃ d : End ℂ V →ₗ[ℂ] End ℂ W, Differential ρ d ∧
      (∀ X Y, joint K ρ X Y ↔ X ∈ directions K ∧ d X = Y) ∧
      ∀ A ∈ directions K, (∀ Z ∈ directions K, LinearMap.trace ℂ W (d A * d Z) = 0) →
        d A = 0 := by
  obtain ⟨d,hd⟩ := differential hr
  refine ⟨d,hd,fun X Y => ?_,fun A ha ht => ?_⟩
  · rw [joint_iff hc hd,linear_directions hc]
  exact trace_detects hc red ρ hr (joint_iff hc hd) A (Submodule.subset_span ha)
    fun Z hz => ht Z ((linear_directions hc Z).mp hz)


end GRMirror
end
end SourceRegularTrace
