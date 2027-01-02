import Conjectures.LanglandsBridgesLiu.Assembly.CentralTests
namespace LiuGlobalTransfer.CentralWeil
noncomputable section
set_option maxHeartbeats 3000000
variable {k Γ : Type} [NormedField k] [Group Γ] {n : ℕ}
variable {L : Subgroup (Mat k n)ˣ} (τ : Γ →* Equiv.Perm (Fin n))
def cy (W : Subgroup Γ) (ρ : Γ → L) :=
  ∀ g ∈ W, ∀ a ∈ W, (ρ (g*a)).val.val = (ρ g).val.val * act τ g (ρ a).val.val
theorem actMul (g : Γ) (a b : Mat k n) :
    act τ g (a*b) = act τ g a * act τ g b := by
  ext i j
  simp only [act,Matrix.of_apply,Matrix.mul_apply]
  exact (Equiv.sum_comp (τ g⁻¹) (fun t => a (τ g⁻¹ i) t * b t (τ g⁻¹ j))).symm

theorem correct {W : Subgroup Γ} {ρ c : Γ → L} (hr : cy τ W ρ) (hc : cy τ W c)
    (center : ∀ g ∈ W, ∀ a : L, Commute (c g).val.val a.val.val) :
    cy τ W (fun g => c g * ρ g) := by
  intro g hg a ha
  change (c (g*a)).val.val * (ρ (g*a)).val.val =
    ((c g).val.val * (ρ g).val.val) * act τ g ((c a).val.val * (ρ a).val.val)
  have comm : Commute (act τ g (c a).val.val) (ρ g).val.val := by
    have h : act τ g (c a).val.val = ((c g)⁻¹ * c (g*a)).val.val := by
      change _ = (c g).val.inv * (c (g*a)).val.val
      rw [hc g hg a ha,← mul_assoc,Units.inv_val,one_mul]
    rw [h]
    have hinv : Commute (c g).val.inv (ρ g).val.val := by
      change (c g).val.inv * (ρ g).val.val = (ρ g).val.val * (c g).val.inv
      calc
        _ = (c g).val.inv * ((ρ g).val.val * (c g).val.val) * (c g).val.inv := by
          rw [mul_assoc, mul_assoc,Units.val_inv,mul_one]
        _ = _ := by rw [← (center g hg (ρ g)).eq,← mul_assoc,Units.inv_val,one_mul]
    exact hinv.mul_left (center (g*a) (W.mul_mem hg ha) (ρ g))
  rw [hc g hg a ha,hr g hg a ha,actMul]
  simp only [mul_assoc]
  rw [← mul_assoc _ (ρ g).val.val,comm.eq,mul_assoc]

-- Permutation identities follow the proof of ETP.wMul in V4ExcursionTernaryPacketExtraction.
theorem words {W : Subgroup Γ} {ρ : Γ → L} (hr : cy τ W ρ)
    {m : ℕ} (y : Fin m → Γ) (hy : ∀ i, y i ∈ W) (w : List (Fin m)) :
    (w.map (fun i => (ρ (y i)).val.val * ETP.per k τ (y i))).prod =
    (ρ (w.map y).prod).val.val * ETP.per k τ (w.map y).prod := by
  induction w with
  | nil =>
    have h := hr 1 W.one_mem 1 W.one_mem
    have a : act τ 1 (ρ 1).val.val = (ρ 1).val.val := by ext; simp [act]
    rw [one_mul,a] at h
    have z := congrArg (fun M => (ρ 1).val.inv * M) h
    simp only [← mul_assoc,Units.inv_val,one_mul] at z
    simp only [List.map_nil,List.prod_nil,← z,one_mul]
    ext; simp [ETP.per,Matrix.one_apply]
  | cons i w ih =>
    let g := y i
    let a := (w.map y).prod
    have ha : a ∈ W := W.list_prod_mem (by simp [hy])
    have e : ETP.per k τ (g*a) = ETP.per k τ g * ETP.per k τ a := by
      ext; simp [Matrix.mul_apply,ETP.per,mul_ite]
    have s : act τ g (ρ a).val.val * ETP.per k τ g = ETP.per k τ g * (ρ a).val.val := by
      ext i j
      have eq (u : Fin n) : i = τ g u ↔ u = τ g⁻¹ i := by
        rw [map_inv]
        exact eq_comm.trans (Equiv.eq_symm_apply (τ g)).symm
      simp only [Matrix.mul_apply,ETP.per,act,Matrix.of_apply,eq,map_inv]
      simp [mul_ite,ite_mul]
    rw [List.map_cons,List.prod_cons,ih,List.map_cons,List.prod_cons,hr g (hy i) a ha,e,
      ← mul_assoc _ (ETP.per k τ g),mul_assoc _ (act τ g _),s]
    simp only [mul_assoc,g,a]
end
end LiuGlobalTransfer.CentralWeil
