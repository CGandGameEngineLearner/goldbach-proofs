
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.SphericalProjectorOrbit


/-!
# Spherical projection

Average over the finite set of distinct K × K translates. The uniform mass on a
transitive finite orbit is the pushforward of normalized Haar mass. Inversion
identifies the orbit with that of its Fourier transform.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
open scoped MatrixFourier MatrixFourier.Data

namespace Data
variable {n : ℕ} {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F]
  (D : Data F n)

variable [IsUltrametricDist F]

def translates (f : Mat F n → ℂ) : Finset (Mat F n → ℂ) := by
  classical
  exact if h : (D.orbit f).Finite then h.toFinset else ∅

def project (f : Mat F n → ℂ) : Mat F n → ℂ :=
  ((D.translates f).card : ℂ)⁻¹ • ∑ u ∈ D.translates f, u

def spherical (f : Mat F n → ℂ) : Prop := ∀ g ∈ D.K, ∀ h ∈ D.K, pull g h f = f

theorem project_fixed {f : Mat F n → ℂ} (hf : D.spherical f) : D.project f = f := by
  classical
  have e : D.orbit f = {f} := by
    ext u
    refine ⟨?_, fun h => (Set.mem_singleton_iff.mp h).symm ▸ D.mem_orbit f⟩
    rintro ⟨g, hg, h, hh, rfl⟩
    exact hf g hg h hh
  have t : D.translates f = {f} := by
    unfold translates
    rw [dite_eq_left (show (D.orbit f).Finite by rw [e]; exact Set.finite_singleton _)]
    ext u
    simp [e]
  simp [project, t]

theorem project_standard : D.project D.standard = D.standard :=
  D.project_fixed (fun _ hg _ hh => D.pull_standard hg hh)

variable [ProperSpace F]

theorem mem_translates {f u : Mat F n → ℂ} (hf : f ∈ D.schwartz) :
    u ∈ D.translates f ↔ u ∈ D.orbit f := by
  classical
  rw [translates, dite_eq_left (D.finite_orbit hf), Set.Finite.mem_toFinset]

theorem card_translates_ne {f : Mat F n → ℂ} (hf : f ∈ D.schwartz) :
    ((D.translates f).card : ℂ) ≠ 0 := by
  exact_mod_cast (Finset.card_pos.mpr
    (show (D.translates f).Nonempty from ⟨f, (D.mem_translates hf).mpr (D.mem_orbit f)⟩)).ne'

theorem project_mem {f : Mat F n → ℂ} (hf : f ∈ D.schwartz) : D.project f ∈ D.schwartz := by
  exact D.schwartz.smul_mem _ (D.schwartz.sum_mem (fun _ hu =>
    D.orbit_schwartz hf ((D.mem_translates hf).mp hu)))

theorem project_invariant {f : Mat F n → ℂ} (hf : f ∈ D.schwartz)
    {g h : GroupMat F n} (hg : g ∈ D.K) (hh : h ∈ D.K) (X : Mat F n) :
    D.project f (g.val * X * h.val) = D.project f X := by
  have perm {a b : GroupMat F n} (ha : a ∈ D.K) (hb : b ∈ D.K)
      (u : Mat F n → ℂ) (hu : u ∈ D.translates f) : pull a b u ∈ D.translates f :=
    (D.mem_translates hf).mpr (D.pull_mem_orbit ha hb ((D.mem_translates hf).mp hu))
  simp only [project, Pi.smul_apply, Finset.sum_apply]
  congr 1
  exact Finset.sum_bij' (fun u _ => pull g h u) (fun u _ => pull g⁻¹ h⁻¹ u)
    (perm hg hh) (perm (D.K.inv_mem hg) (D.K.inv_mem hh)) (fun u _ => pull_inv _ _ _)
    (fun u _ => by rw [pull_pull, inv_mul_cancel, mul_inv_cancel, pull_one]) (fun _ _ => rfl)

theorem project_spherical {f : Mat F n → ℂ} (hf : f ∈ D.schwartz) :
    D.spherical (D.project f) := fun _ hg _ hh => funext (D.project_invariant hf hg hh)

theorem project_idempotent {f : Mat F n → ℂ} (hf : f ∈ D.schwartz) :
    D.project (D.project f) = D.project f := D.project_fixed (D.project_spherical hf)

omit [ProperSpace F] in
theorem project_pull {g h : GroupMat F n} (hg : g ∈ D.K) (hh : h ∈ D.K) (f : Mat F n → ℂ) :
    D.project (pull g h f) = D.project f := by
  have e : D.orbit (pull g h f) = D.orbit f := by
    ext u
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact D.pull_mem_orbit ha hb ⟨g, hg, h, hh, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact D.pull_mem_orbit ha hb ⟨_, D.K.inv_mem hg, _, D.K.inv_mem hh, pull_inv _ _ _⟩
  have t : D.translates (pull g h f) = D.translates f := by
    classical
    exact congrArg (fun s : Set (Mat F n → ℂ) => if h : s.Finite then h.toFinset else ∅) e
  rw [project, project, t]

end Data
end LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
end

/-!
# Linearity of the spherical projector

The orbit sizes of Φ, Ψ and Φ + Ψ can differ. Passing to the simultaneous orbit of the
pair resolves this: every equivariant image receives the same multiplicity at every point.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
open scoped MatrixFourier MatrixFourier.Data

namespace Data
variable {n : ℕ} {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F]
  (D : Data F n)

abbrev Pair (F : Type*) (n : ℕ) := (Mat F n → ℂ) × (Mat F n → ℂ)

def pullPair (g h : GroupMat F n) (p : Pair F n) : Pair F n :=
  (pull g h p.1, pull g h p.2)

omit [MeasurableSpace F] in
theorem pullPair_inv (g h : GroupMat F n) (p : Pair F n) :
    pullPair g⁻¹ h⁻¹ (pullPair g h p) = p := by
  simp only [pullPair, pull_inv]

variable [IsUltrametricDist F]

def joint (f u : Mat F n → ℂ) : Set (Pair F n) :=
  {p | ∃ g ∈ D.K, ∃ h ∈ D.K, pullPair g h (f, u) = p}

theorem joint_mem (f u : Mat F n → ℂ) : (f, u) ∈ D.joint f u :=
  ⟨1, D.K.one_mem, 1, D.K.one_mem, by simp [pullPair, pull_one]⟩

theorem joint_stable {f u : Mat F n → ℂ} {g h : GroupMat F n} (hg : g ∈ D.K) (hh : h ∈ D.K)
    {p : Pair F n} (hp : p ∈ D.joint f u) : pullPair g h p ∈ D.joint f u := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hp
  exact ⟨_, D.K.mul_mem ha hg, _, D.K.mul_mem hh hb, by simp [pullPair, pull_pull]⟩

variable [ProperSpace F]

theorem joint_finite {f u : Mat F n → ℂ} (hf : f ∈ D.schwartz) (hu : u ∈ D.schwartz) :
    (D.joint f u).Finite := by
  apply ((D.finite_orbit hf).prod (D.finite_orbit hu)).subset
  rintro _ ⟨g, hg, h, hh, rfl⟩
  exact ⟨⟨g, hg, h, hh, rfl⟩, ⟨g, hg, h, hh, rfl⟩⟩

theorem project_joint {f u : Mat F n → ℂ} (hf : f ∈ D.schwartz) (hu : u ∈ D.schwartz)
    (P : Pair F n → Mat F n → ℂ) (hP : ∀ g h p, P (pullPair g h p) = pull g h (P p))
    (hp : P (f, u) ∈ D.schwartz) :
    D.project (P (f, u)) = (((D.joint_finite hf hu).toFinset.card : ℂ)⁻¹ •
      ∑ p ∈ (D.joint_finite hf hu).toFinset, P p) := by
  classical
  let s := (D.joint_finite hf hu).toFinset
  let t := D.translates (P (f, u))
  let B := fun v => s.filter (fun p => P p = v)
  let c := (B (P (f, u))).card
  have maps : ∀ p ∈ s, P p ∈ t := by
    intro p hp'
    obtain ⟨g, hg, h, hh, rfl⟩ := (D.joint_finite hf hu).mem_toFinset.mp hp'
    exact (D.mem_translates hp).mpr ⟨g, hg, h, hh, (hP g h _).symm⟩
  have perm {g h : GroupMat F n} (hg : g ∈ D.K) (hh : h ∈ D.K) {p v} (a : p ∈ B v) :
      pullPair g h p ∈ B (pull g h v) := by
    obtain ⟨hs, eq⟩ := Finset.mem_filter.mp a
    exact Finset.mem_filter.mpr ⟨(D.joint_finite hf hu).mem_toFinset.mpr (D.joint_stable hg hh
      ((D.joint_finite hf hu).mem_toFinset.mp hs)), by rw [hP, eq]⟩
  have fib (v) (hv : v ∈ t) : (B v).card = c := by
    obtain ⟨g, hg, h, hh, rfl⟩ := (D.mem_translates hp).mp hv
    symm
    refine Finset.card_bij' (fun p _ => pullPair g h p) (fun p _ => pullPair g⁻¹ h⁻¹ p)
      (fun _ a => perm hg hh a) (fun _ b => ?_) (fun _ _ => pullPair_inv _ _ _) ?_
    · simpa only [pull_inv] using perm (D.K.inv_mem hg) (D.K.inv_mem hh) b
    · intro p _
      simpa only [inv_inv] using pullPair_inv g⁻¹ h⁻¹ p
  have sum : ∑ p ∈ s, P p = (c : ℂ) • ∑ v ∈ t, v := by
    rw [← Finset.sum_fiberwise_of_maps_to maps P, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    calc
      _ = ∑ _ ∈ B v, v := Finset.sum_congr rfl (fun p hp' => (Finset.mem_filter.mp hp').2)
      _ = _ := by rw [Finset.sum_const, fib v hv, Nat.cast_smul_eq_nsmul]
  have card : (s.card : ℂ) = t.card * (c : ℂ) := by
    have eq : s.card = t.card * c := by
      calc
        s.card = ∑ v ∈ t, (B v).card := by
          symm
          exact (Finset.sum_card_fiberwise_eq_card_filter s t P).trans
            (congrArg Finset.card (Finset.filter_true_of_mem maps))
        _ = ∑ _ ∈ t, c := Finset.sum_congr rfl fib
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    exact_mod_cast eq
  have nz : (c : ℂ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero_of_mem (show (f, u) ∈ B (P (f, u)) from
      Finset.mem_filter.mpr ⟨(D.joint_finite hf hu).mem_toFinset.mpr (D.joint_mem _ _), rfl⟩)
  change _ = (s.card : ℂ)⁻¹ • ∑ p ∈ s, P p
  rw [sum, card, mul_inv, smul_smul, mul_assoc, inv_mul_cancel₀ nz, mul_one]
  rfl

theorem project_add {f u : Mat F n → ℂ} (hf : f ∈ D.schwartz) (hu : u ∈ D.schwartz) :
    D.project (f + u) = D.project f + D.project u := by
  have h := D.project_joint hf hu (fun p => p.1 + p.2) (fun _ _ _ => rfl)
    (D.schwartz.add_mem hf hu)
  change D.project (f + u) = _ at h
  rw [Finset.sum_add_distrib, smul_add] at h
  exact h.trans (congrArg₂ (· + ·) (D.project_joint hf hu Prod.fst (fun _ _ _ => rfl) hf).symm
    (D.project_joint hf hu Prod.snd (fun _ _ _ => rfl) hu).symm)

theorem project_smul (a : ℂ) {f : Mat F n → ℂ} (hf : f ∈ D.schwartz) :
    D.project (a • f) = a • D.project f := by
  have h := D.project_joint hf hf (fun p => a • p.1) (fun _ _ _ => rfl)
    (D.schwartz.smul_mem a hf)
  change D.project (a • f) = _ at h
  rw [← Finset.smul_sum, smul_comm] at h
  exact h.trans (congrArg (a • ·) (D.project_joint hf hf Prod.fst (fun _ _ _ => rfl) hf).symm)

def projector : D.schwartz →ₗ[ℂ] D.schwartz where
  toFun f := ⟨D.project f, D.project_mem f.property⟩
  map_add' f g := Subtype.ext (D.project_add f.property g.property)
  map_smul' a f := Subtype.ext (D.project_smul a f.property)

theorem projector_idem : D.projector.comp D.projector = D.projector := by
  apply LinearMap.ext
  intro f
  exact Subtype.ext (D.project_idempotent f.property)

variable [SecondCountableTopology F] [BorelSpace F]

theorem jacobian_K {g h : GroupMat F n} (hg : g ∈ D.K) (hh : h ∈ D.K) :
    (‖(g * h).val.det‖ : ℂ) ^ (-(n : ℤ)) = 1 := by
  have H := D.equivariance g h D.standard 0
  change D.fourier (pull g h D.standard) 0 = _ at H
  have h₀ : D.standard 0 = 1 := by
    rw [standard, cell, D.tile_zero]
    exact Set.indicator_of_mem (D.mem_box_zero _) _
  rw [D.pull_standard hg hh, D.fourier_standard, mul_zero, zero_mul, h₀, mul_one] at H
  exact H.symm

theorem fourier_pull {g h : GroupMat F n} (hg : g ∈ D.K) (hh : h ∈ D.K) (f : Mat F n → ℂ) :
    D.fourier (pull g h f) = pull h⁻¹ g⁻¹ (D.fourier f) := by
  funext Y
  unfold pull
  rw [D.equivariance, D.jacobian_K hg hh, one_mul]

theorem fourier_sum {ι : Type*} (s : Finset ι) (v : ι → Mat F n → ℂ)
    (hv : ∀ i ∈ s, v i ∈ D.schwartz) :
    D.fourier (∑ i ∈ s, v i) = ∑ i ∈ s, D.fourier (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D.fourier_zero]
  | @insert i s hi ih =>
    have h := fun j (hj : j ∈ s) => hv j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      D.fourier_add (hv _ (Finset.mem_insert_self _ _)) (D.schwartz.sum_mem h), ih h]

theorem fourier_orbit {f : Mat F n → ℂ} (hf : f ∈ D.schwartz) :
    Set.BijOn D.fourier (D.orbit f) (D.orbit (D.fourier f)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨g, hg, h, hh, rfl⟩
    exact ⟨_, D.K.inv_mem hh, _, D.K.inv_mem hg, (D.fourier_pull hg hh f).symm⟩
  · intro u hu v hv he
    have e := congrArg D.fourier he
    rw [D.inversion (D.orbit_schwartz hf hu), D.inversion (D.orbit_schwartz hf hv)] at e
    funext X
    simpa using congrFun e (-X)
  · rintro _ ⟨g, hg, h, hh, rfl⟩
    refine ⟨_, ⟨_, D.K.inv_mem hh, _, D.K.inv_mem hg, rfl⟩, ?_⟩
    rw [D.fourier_pull (D.K.inv_mem hh) (D.K.inv_mem hg), inv_inv, inv_inv]

theorem fourier_project {f : Mat F n → ℂ} (hf : f ∈ D.schwartz) :
    D.fourier (D.project f) = D.project (D.fourier f) := by
  classical
  have ht : D.translates (D.fourier f) = (D.translates f).image D.fourier := by
    ext u
    rw [D.mem_translates (D.fourier_mem hf), Finset.mem_image,
      ← (D.fourier_orbit hf).image_eq]
    simp only [Set.mem_image, D.mem_translates hf]
  have hi : Set.InjOn D.fourier (D.translates f : Set (Mat F n → ℂ)) := by
    intro u hu v hv
    exact (D.fourier_orbit hf).injOn ((D.mem_translates hf).mp hu) ((D.mem_translates hf).mp hv)
  rw [project, project, ht, D.fourier_smul, Finset.card_image_of_injOn hi,
    Finset.sum_image hi, D.fourier_sum _ _ (fun _ hu =>
      D.orbit_schwartz hf ((D.mem_translates hf).mp hu))]

end Data
end LanglandsAutomorphic.GodementJacquetCS.MatrixFourier
