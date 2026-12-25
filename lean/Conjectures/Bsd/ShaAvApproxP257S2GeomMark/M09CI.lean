import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S2GeomMark.M08CI

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)

noncomputable section
namespace Conjectures.Bsd.ShaAvApproxP257S2GeomMark

-- ==== SOURCE: OAI.NumberTheory.ShaAV.AG.CI.Count ====
section
/-!
# Counting transverse intersections via Hilbert asymptotics
-/

namespace SAV.CI

open Filter
open scoped Topology

private lemma tendsto_multichoose (g : ℕ) :
    Tendsto (fun n : ℕ => (g.multichoose n : ℝ) / (n : ℝ)^g) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := (NN.tendsto_shift_choose (1+g) 1 g).sub (NN.tendsto_shift_choose g 1 g)
  rw [sub_self] at h
  refine h.congr fun n => ?_
  rw [← sub_div, ← add_assoc]
  congr 1
  rw [sub_eq_iff_eq_add', ← Nat.cast_add]
  congr 1
  rw [← Nat.sum_range_multichoose, ← Nat.sum_range_multichoose, Finset.sum_range_succ]

private lemma tendsto_between (g s a : ℕ) (h : ℕ → ℕ)
    (hl : ∀ n, s * (n+g).choose g ≤ h n)
    (hu : ∀ n, h n ≤ s * (n+g).choose g + a * g.multichoose n) :
    Tendsto (fun n : ℕ => (h n : ℝ) / (n : ℝ)^g)
      atTop (𝓝 ((s : ℝ) / g.factorial)) := by
  have l := (NN.tendsto_shift_choose g 0 g).const_mul (s : ℝ)
  simp only [add_zero, mul_one_div] at l
  have u := l.add ((tendsto_multichoose g).const_mul (a : ℝ))
  rw [mul_zero, add_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le l u (fun n => ?_) (fun n => ?_)
  · dsimp only
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast hl n
  · dsimp only
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast hu n

variable [Conjectures.Bsd.ShaAvApproxBaseV1.NNData] [Conjectures.Bsd.ShaAvApproxBaseV1.NNTheory] (X : AV) {d : ℕ}

private lemma tendsto_hilbert (hd : 0 < d) (M : ℕ) :
    Tendsto (fun n : ℕ => (Module.finrank ℂ (X.toPV.forms (M+n*d)) : ℝ) / (n : ℝ)^(Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X))
      atTop (𝓝 ((Conjectures.Bsd.ShaAvApproxBaseV1.avE X : ℝ) * d^(Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X) / (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X).factorial)) := by
  have h : Tendsto (fun n => n*d) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hd) tendsto_id
  rw [← div_mul_eq_mul_div]
  refine (((SAV.AV.tendsto_hilbert_shift X M 0).comp h).mul_const _).congr fun n => ?_
  simp only [Function.comp_apply, add_zero]
  rw [add_comm M, Nat.cast_mul, mul_pow, ← div_div, div_mul_cancel₀ _ (by positivity)]

lemma count [Conjectures.Bsd.ShaAvApproxBaseV1.SmoothKit]
    (harc : ∀ x : X, ∃ ξ : Conjectures.Bsd.ShaAvApproxBaseV1.Arc X.toPV (Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X)), ξ.base = x ∧ LinearIndependent ℂ (SAV.PV.Inf.velocity ξ))
    {f : Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X) → X → ℂ} (hd : 0 < d) (hf : ∀ i, f i ∈ X.toPV.forms d)
    (ht : Conjectures.Bsd.ShaAvApproxBaseV1.Transverse X.toPV d f) :
    (zeros f).ncard = Conjectures.Bsd.ShaAvApproxBaseV1.avE X * d^(Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X) := by
  choose ξ hb hv using fun x : zeros f => harc x
  obtain ⟨r, -, hr⟩ := exists_bound X.toPV
  let M := r*d
  have hM (n) : Conjectures.Bsd.ShaAvApproxBaseV1.CI.Interp X.toPV d f (M+n*d) := hr hd hf ht (Nat.le_add_right M _)
  have h := tendsto_nhds_unique
    (tendsto_between (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X) (zeros f).ncard _ _ (lower hf ht hM ξ hb hv) (upper hM))
    (tendsto_hilbert X hd M)
  rw [div_left_inj' (by exact_mod_cast (Nat.factorial_pos (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X)).ne')] at h
  exact_mod_cast h

end SAV.CI
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.Smooth.Dimension ====
section
section
noncomputable section
namespace SAV.PV.Inf

variable {X : AV} {σ : Type*} [Fintype σ]

private lemma lift_map_eq' {Y : PV} {R S : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
    [CommRing S] [Algebra ℂ S] [Aug S] (x : Y) (f : R →ₐ[ℂ] S) :
    Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift Y x : Conjectures.Bsd.ShaAvApproxBaseV1.Inf Y R) f =
      Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift Y x :=
  (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.mk.injEq ..).mpr ⟨rfl, funext fun i => by
    change f (algebraMap ℂ R (Y.coord x i)) = algebraMap ℂ S (Y.coord x i)
    exact f.commutes _⟩

lemma linearIndependent_dirs_translate (p : Conjectures.Bsd.ShaAvApproxBaseV1.Inf X.toPV (MultiDual σ)) (z : X.pts) :
    LinearIndependent ℂ (SAV.PV.Inf.dirs (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV z + p)) ↔
      LinearIndependent ℂ (SAV.PV.Inf.dirs p) := by
  have h1 : X.coord (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV z + p).base
      (X.lead (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV z + p).base) ≠ 0 := by
    rw [SAV.PV.coord_lead]; exact one_ne_zero
  have h2 : X.coord p.base (X.lead p.base) ≠ 0 := by
    rw [SAV.PV.coord_lead]; exact one_ne_zero
  rw [← SAV.PV.Inf.dirsAff_lead (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV z + p),
      ← SAV.PV.Inf.dirsAff_lead p,
      SAV.PV.Inf.linearIndependent_dirsAff_iff _ h1,
      SAV.PV.Inf.linearIndependent_dirsAff_iff _ h2]
  simp only [SAV.PV.Inf.add_map, lift_map_eq']
  exact forall_congr' fun c => imp_congr add_left_cancel_iff Iff.rfl

lemma linearIndependent_velocity_translate (ξ : Conjectures.Bsd.ShaAvApproxBaseV1.Arc X.toPV σ) (z : X.pts) :
    LinearIndependent ℂ (SAV.PV.Inf.velocity (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV z + ξ)) ↔
      LinearIndependent ℂ (SAV.PV.Inf.velocity ξ) := by
  rw [← SAV.PV.Inf.dirs_map_trunc, ← SAV.PV.Inf.dirs_map_trunc ξ,
      SAV.PV.Inf.add_map, lift_map_eq', linearIndependent_dirs_translate]

end SAV.PV.Inf
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.Smooth.VelocityArc ====
section
section
noncomputable section
namespace SAV
open MvPowerSeries

namespace PV.Inf
variable {X : PV} {σ : Type*} (ξ : Conjectures.Bsd.ShaAvApproxBaseV1.Arc X σ)

def velocityAff (i : X.ι) (j : σ) (k : X.ι) : ℂ :=
  coeff (Finsupp.single j 1) (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.aff ξ i k)

lemma velocityAff_eq (i : X.ι) :
    velocityAff ξ i = SAV.PV.Inf.dirsAff (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map ξ MultiDual.trunc) i := by
  funext j k
  dsimp only [velocityAff, SAV.PV.Inf.dirsAff, Conjectures.Bsd.ShaAvApproxBaseV1.Inf.aff, Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map]
  rw [← Conjectures.Bsd.ShaAvApproxBaseV1.Aug.map_inverse MultiDual.trunc, ← map_mul]
  rfl

lemma velocityAff_mem_tangent {i : X.ι} (hi : X.coord ξ.base i ≠ 0) (j : σ) :
    velocityAff ξ i j ∈ Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X ξ.base i := by
  rw [velocityAff_eq]
  exact SAV.PV.Inf.dirsAff_mem_tangent (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map ξ MultiDual.trunc) hi j

lemma linearIndependent_velocity_iff [Fintype σ] {i : X.ι} (hi : X.coord ξ.base i ≠ 0) :
    LinearIndependent ℂ (SAV.PV.Inf.velocity ξ) ↔ LinearIndependent ℂ (velocityAff ξ i) := by
  rw [velocityAff_eq, ← SAV.PV.Inf.dirs_map_trunc]
  exact SAV.PV.Inf.linearIndependent_dirs_iff (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.map ξ MultiDual.trunc) hi

end PV.Inf

namespace AV

lemma exists_regular_arc [Conjectures.Bsd.ShaAvApproxBaseV1.SmoothKit] (X : AV) (x : X.pts) :
    ∃ ξ : Conjectures.Bsd.ShaAvApproxBaseV1.Arc X.toPV (Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X)),
      ξ.base = x ∧ LinearIndependent ℂ (SAV.PV.Inf.velocity ξ) := by
  have h0 : X.coord 0 (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.den X) ≠ 0 := by
    change X.coord 0 (X.lead 0) ≠ 0; rw [SAV.PV.coord_lead]; exact one_ne_zero
  let T := Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.tangent X.toPV 0 (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.den X)
  have hdim : Module.finrank ℂ T = Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X :=
    Conjectures.Bsd.ShaAvApproxBaseV1.SmoothKit.dim X 0 (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.den X) h0
  let e : T ≃ₗ[ℂ] (Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X) → ℂ) :=
    (Module.finBasisOfFinrankEq ℂ T hdim).equivFun
  let φ : (Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X)) → (X.ι → ℂ) →ₗ[ℂ] ℂ := fun a =>
    ((LinearMap.proj a).comp e.toLinearMap).exists_extend.choose
  let d0 : X.ι := Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.den X
  let ψ : (Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X)) → (X.ι → ℂ) →ₗ[ℂ] ℂ := fun a =>
    φ a - (φ a (X.coord 0)) • LinearMap.proj d0
  have hψ_eval (a : Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X)) (v : X.ι → ℂ) :
      ∑ j, ψ a (Pi.single j 1) * v j = ψ a v := by
    have hv : v = ∑ j, v j • Pi.single j 1 := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    calc ∑ j, ψ a (Pi.single j 1) * v j
        = ψ a (∑ j, v j • Pi.single j 1) := by
              rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [map_smul, smul_eq_mul, mul_comm]
      _ = ψ a v := by rw [← hv]
  have hψ_T (a : Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X)) (v : T) : ψ a v.val = e v a := by
    have hφ : (φ a).comp T.subtype = (LinearMap.proj a).comp e.toLinearMap :=
      ((LinearMap.proj a).comp e.toLinearMap).exists_extend.choose_spec
    have hv0 : v.val d0 = 0 := v.property.1
    change φ a v.val - φ a (X.coord 0) * v.val d0 = e v a
    rw [hv0, mul_zero, sub_zero]
    exact congrFun (congrArg DFunLike.coe hφ) v
  have hcenter : ∀ a, ∑ j, ψ a (Pi.single j 1) * X.coord 0 j = 0 := fun a => by
    rw [hψ_eval]
    change φ a (X.coord 0) - φ a (X.coord 0) * X.coord 0 d0 = 0
    have hd1 : X.coord 0 d0 = 1 := SAV.PV.coord_lead X.toPV 0
    rw [hd1, mul_one, sub_self]
  have hsep : ∀ v ∈ T, (∀ a, ∑ j, ψ a (Pi.single j 1) * v j = 0) → v = 0 := fun v hv hz => by
    have hev : e ⟨v, hv⟩ = 0 := funext fun a => by rw [← hψ_T a ⟨v, hv⟩, ← hψ_eval a v]; exact hz a
    exact congrArg Subtype.val (e.injective (hev.trans e.map_zero.symm))
  let p : Conjectures.Bsd.ShaAvApproxBaseV1.Params X :=
    ⟨fun a j => ψ a (Pi.single j 1), hcenter, hsep⟩
  have hreg : Conjectures.Bsd.ShaAvApproxBaseV1.Params.Reg p 0 := ⟨h0, hsep⟩
  obtain ⟨ξ, hξ⟩ := Conjectures.Bsd.ShaAvApproxBaseV1.SmoothKit.exists_arc p 0 hreg
  have hli : LinearIndependent ℂ (SAV.PV.Inf.velocity ξ) := by
    rw [SAV.PV.Inf.linearIndependent_velocity_iff ξ (i := Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.den X) (by rwa [hξ.1])]
    apply LinearIndependent.of_comp (SAV.AV.Params.lin p)
    have heq : (SAV.AV.Params.lin p) ∘ SAV.PV.Inf.velocityAff ξ (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.den X) =
        ⇑(Pi.basisFun ℂ (Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X))) := by
      funext j a
      change ∑ k, p.mat a k * coeff (Finsupp.single j 1) (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.aff ξ (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.den X) k) = (Pi.basisFun ℂ (Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X)) j) a
      have hcoeff : coeff (Finsupp.single j 1) (Conjectures.Bsd.ShaAvApproxBaseV1.Params.evalInf p ξ a) =
        ∑ k, p.mat a k * coeff (Finsupp.single j 1) (Conjectures.Bsd.ShaAvApproxBaseV1.Inf.aff ξ (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.den X) k) := by
        change coeff (Finsupp.single j 1) (∑ k, algebraMap ℂ _ (p.mat a k) * Conjectures.Bsd.ShaAvApproxBaseV1.Inf.aff ξ (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.den X) k) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Algebra.smul_def, map_smul, smul_eq_mul]
      rw [← hcoeff, hξ.2 a]
      have eij : (Finsupp.single j 1 : Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X) →₀ ℕ) = Finsupp.single a 1 ↔ a = j := by
        constructor
        · intro he; by_contra hne; simpa [hne] using DFunLike.congr_fun he j
        · rintro rfl; rfl
      simp [coeff_X, coeff_C, Pi.basisFun_apply, Pi.single_apply, eij]
    rw [heq]
    exact (Pi.basisFun ℂ (Fin (Conjectures.Bsd.ShaAvCoarseV1.SAV.AV.g X))).linearIndependent
  refine ⟨Conjectures.Bsd.ShaAvApproxBaseV1.Inf.lift X.toPV x + ξ, ?_, ?_⟩
  · change x + ξ.base = x; rw [hξ.1, add_zero]
  · exact (SAV.PV.Inf.linearIndependent_velocity_translate ξ x).mpr hli

end AV
end SAV
end
end
end


-- ==== SOURCE: OAI.NumberTheory.ShaAV.AG.CI ====
section
namespace SAV.CI

instance ci_theory_inst [Conjectures.Bsd.ShaAvApproxBaseV1.NNData] [Conjectures.Bsd.ShaAvApproxBaseV1.NNTheory] [Conjectures.Bsd.ShaAvApproxBaseV1.SmoothKit] : Conjectures.Bsd.ShaAvApproxBaseV1.CI.Theory where
  bound := exists_bound
  card X := count X (SAV.AV.exists_regular_arc X)

end SAV.CI
end

end Conjectures.Bsd.ShaAvApproxP257S2GeomMark
