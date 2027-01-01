import Mathlib
import Conjectures.Cuts.Refute0c1f5fb46d4c0b9582371ee8.Representation
import Conjectures.Cuts.Refute0c1f5fb46d4c0b9582371ee8.Commens
import Conjectures.Cuts.Refute0c1f5fb46d4c0b9582371ee8.Infinity
import Conjectures.Cuts.Refute0c1f5fb46d4c0b9582371ee8.Reduction
import Conjectures.Cuts.Refute0c1f5fb46d4c0b9582371ee8.Local

noncomputable section
namespace AT2.Ex
open LocalTau Matrix

local instance decF : DecidableEq F := Classical.decEq _
local instance dvr : IsDiscreteValuationRing Ainf :=
  inferInstanceAs (IsDiscreteValuationRing (RatFunc.inftyValuation k).valuationSubring)
local instance frac : IsFractionRing Ainf F :=
  inferInstanceAs (IsFractionRing (RatFunc.inftyValuation k).valuationSubring F)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem regular (x : F) : x ∈ Ainf ↔ IsIntegral (RatFunc.inftyValuation k).valuationSubring x := by
  rw [IsIntegrallyClosed.isIntegral_iff]
  constructor
  · intro h
    exact ⟨⟨x,h⟩,rfl⟩
  · rintro ⟨a,rfl⟩
    exact a.property

theorem scalar_center (z : Aˣ) : scalarGL z ∈ Subgroup.center G :=
  Subgroup.mem_center_iff.mpr fun x => (AU.scalar_comm z x).symm

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem center_deep (x : K0) (hx : x.val ∈ AU.D) (hk : x ∈ K_open) :
    x ∈ Subgroup.center K0 := by
  obtain ⟨a,z,he⟩ := AU.split_constant x hx
  let y := x * (constK a)⁻¹
  have hy : y.val = scalarGL z := by
    change x.val * (constK a).val⁻¹ = _
    rw [constK_val]
    change x.val = scalarGL z * constEmb a at he
    rw [he, mul_inv_cancel_right]
  have hr := red0_center y (hy.symm ▸ scalar_center z)
  have h0 : red0 x = 1 := hk.1
  have ha : a = 1 := by
    change red0 (x * (constK a)⁻¹) = 1 at hr
    simpa only [map_mul, map_inv, red0_const, h0, one_mul, inv_eq_one] using hr
  have hz : x.val ∈ Subgroup.center G := by
    have e : x.val = scalarGL z * constEmb a := he
    rw [e,ha,map_one,mul_one]
    exact scalar_center z
  exact Subgroup.mem_center_iff.mpr fun u => Subtype.ext (Subgroup.mem_center_iff.mp hz u.val)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem commensurate (L : Subgroup G) (hl : L ≤ K0) (hi : (L.subgroupOf K0).FiniteIndex)
    (a : G) : ((L.comap (MulAut.conj a).toMonoidHom).subgroupOf K0).FiniteIndex := by
  have he : L.comap (MulAut.conj a).toMonoidHom = L.map (MulAut.conj a⁻¹).toMonoidHom := by
    ext x
    rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, inv_inv]
    rfl
  rw [he]
  exact AX.K_conj_finiteIndex _ L hl hi

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 250000 in
def M : Model G where
  D := G_F ⊔ scalarGL.range
  K := K0
  s := τ
  sign := by
    intro x
    rcases τ_cases x with h | h <;> simp [h]
  compat := by
    intro x hx
    obtain ⟨a,z,he⟩ := AU.split_constant x hx
    exact τ_scalar_const x z a he
  other := AU.other τ (fun x b h hf hi => τ_upper x b h (hf v0) hi)
  B := K_open
  normal := by unfold K_open; infer_instance
  small := K_open_finite
  deep := K_open_le
  central := center_deep
  comm := commensurate

def χ : G →* ℂˣ := InfChar.η.comp GeneralLinearGroup.det

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem χ_D (d : G) (hd : d ∈ AU.D) : χ d = 1 := by
  obtain ⟨z,m,he⟩ := AU.split_D hd
  change d = scalarGL z * GeneralLinearGroup.map diagEmb m at he
  rw [he, map_mul]
  have h₁ : χ (scalarGL z) = 1 := by
    change InfChar.η (GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 2) z)) = 1
    rw [GeneralLinearGroup.det_scalar, Fintype.card_fin]
    exact InfChar.η_sq _
  have h₂ : χ (GeneralLinearGroup.map diagEmb m) = 1 := by
    have e : GeneralLinearGroup.det (GeneralLinearGroup.map diagEmb m) =
        Units.map diagEmb.toMonoidHom (GeneralLinearGroup.det m) := by
      apply Units.ext
      exact (RingHom.map_det diagEmb m.val).symm
    change InfChar.η (GeneralLinearGroup.det (GeneralLinearGroup.map diagEmb m)) = 1
    rw [e]
    exact InfChar.η_diag _
  rw [h₁,h₂,one_mul]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 250000 in
def C : M.Char where
  χ := χ
  sign := fun x => InfChar.η_sign x.det
  rat := χ_D
  wild := by
    intro T
    obtain ⟨h,hh,ht⟩ := InfChar.exists_conjugates T
    refine ⟨h,hh,fun a ha => ?_⟩
    obtain ⟨b,hb,hf,hi⟩ := ht a ha
    exact ⟨b,hb,τ_eq_one b hf hi⟩

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem flips : M.Flips N₁ := by
  intro y
  obtain ⟨n,x,hx,hs⟩ := odd_conjugate y
  refine ⟨n,x,?_,?_⟩
  · change n.val * y = y * x.val
    rw [hx]; group
  · change (τ x : ℂ) = -1
    exact congrArg (fun t : ℂˣ => (t : ℂ)) hs

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem unip (n : N₁) : C.χ n.val = 1 := by
  obtain ⟨a,ha⟩ := N₁_shape n
  have hd : GeneralLinearGroup.det (up a) = 1 := by
    apply Units.ext
    rw [GeneralLinearGroup.val_det_apply, up_val, Matrix.det_fin_two]
    simp
  change InfChar.η (GeneralLinearGroup.det n.val) = 1
  rw [ha, hd, map_one]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem trivial_infty (x : G)
    (h : ∀ (i j : Fin 2) (w : InfP), (x.val i j).2 w = if i = j then 1 else 0) :
    C.χ x = 1 := by
  apply InfChar.η_trivial (GeneralLinearGroup.det x)
  funext w
  have he : GeneralLinearGroup.map (evInf w) x = 1 := by
    apply GeneralLinearGroup.ext
    intro i j
    rw [Units.val_one, Matrix.one_apply]
    exact h i j w
  have hd := congrArg (fun g : GL₂ (w.adicCompletion F) => g.val.det) he
  exact (RingHom.map_det (evInf w) x.val).trans (hd.trans Matrix.det_one)


set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 250000 in
def Smooth (f : G → ℂ) : Prop :=
  let isCuspAt : Subgroup G → (G → ℂ) → Prop := fun K f =>
    K ≤ K0 ∧ (K.subgroupOf K0).FiniteIndex ∧
    (∀ γ ∈ G_F, ∀ g : G, f (γ * g) = f g) ∧
    (∀ h ∈ K, ∀ g : G, f (g * h) = f g) ∧
    (∀ z : Aˣ, ∀ g : G, f (scalarGL z * g) = ((1 : Aˣ →* ℂˣ) z : ℂ) * f g) ∧
    (∀ r : ℕ, 1 ≤ r → r < 2 →
      let N_r : Subgroup G := Subgroup.closure { u : G | (∀ i : Fin 2, u.val i i = 1) ∧ (∀ i j : Fin 2, i ≠ j → ¬ (i.1 < r ∧ r ≤ j.1) → u.val i j = 0) }
      let N_rF : Subgroup N_r := G_F.comap N_r.subtype
      ∀ g : G,
        let H_g : Subgroup N_r := N_rF ⊔ ((K.map (MulAut.conj g).toMonoidHom).comap N_r.subtype)
        ∀ S : Finset (N_r ⧸ H_g), (∀ x : N_r ⧸ H_g, x ∈ S) → Finset.sum S (fun x => f ((Quotient.out x).1 * g)) = 0)
  ∃ K : Subgroup G, isCuspAt K f

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 250000 in
theorem cusp (m : Model G) (hd : m.D = G_F ⊔ scalarGL.range) (hk : m.K = K0)
    (hf : m.Flips N₁) : ∀ f ∈ Cyc m.p, Smooth f := by
  intro f h
  have hl : G_F ≤ m.D := hd.symm ▸ le_sup_left
  have hs : scalarGL.range ≤ m.D := hd.symm ▸ le_sup_right
  obtain ⟨L,hL,hI,hr,hvan⟩ := m.vanishes N₁ N₁_comm G_F hl hf h
  have left := left_cyc m.p_left h
  rw [hk] at hL hI
  refine ⟨L, hL, hI, fun γ hγ => left γ (hl hγ), hr, ?_, ?_⟩
  · intro z x
    simpa only [MonoidHom.one_apply, Units.val_one, one_mul] using
      left (scalarGL z) (hs (show scalarGL z ∈ scalarGL.range from ⟨z,rfl⟩)) x
  · intro r h₁ h₂
    have e : r = 1 := by omega
    subst r
    exact hvan

end AT2.Ex
end
