import Conjectures.EdgePublic.FerroTrueOrbitDensity.PackTransfer
import Conjectures.EdgePublic.FerroTrueOrbitDensity.FourTrace
import Conjectures.EdgePublic.FerroTrueOrbitDensity.PackRate
import Conjectures.EdgePublic.FerroTrueOrbitDensity.PlaceIdeal

noncomputable section
namespace FTOD.Pack
open Matrix Finset NormedSpace
open scoped Classical Matrix.Norms.L2Operator

variable {J Ω n : Type} [Fintype J] [DecidableEq J] [Fintype Ω] [Fintype n] [DecidableEq n]

def context (H M : Mat n) (t x : ℝ) :=
  exp ((1/2:ℝ) • H) * exp ((t*x/2) • M)

theorem energy_shift (R M : Mat n) (h : ℝ) (hm : Mᵀ = M) :
    energy (R * exp ((h/2) • M)) = trace (Rᵀ * R * exp (h • M)) := by
  have hs : (h/2) • M + (h/2) • M = h • M := by rw [← add_smul,add_halves]
  rw [energy,Matrix.transpose_mul,← Matrix.exp_transpose,Matrix.transpose_smul,hm,
    Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc Rᵀ,Matrix.mul_assoc (Rᵀ*R),
    ← Matrix.exp_add_of_commute _ _ (Commute.refl _),hs]

theorem energy_context (R H M : Mat n) (t x : ℝ) (hm : Mᵀ = M) :
    energy (R * context H M t x) =
      let U := R * exp ((1/2:ℝ) • H)
      trace (Uᵀ * U * exp ((t*x) • M)) := by
  rw [context,← Matrix.mul_assoc,energy_shift _ _ _ hm]

theorem energy_insert (Q H M : Mat n) (t x : ℝ)
    (hq : Qᵀ = Q) (hh : Hᵀ = H) (hm : Mᵀ = M) (hc : Commute H M) :
    energy (exp Q * context H M t x) =
      trace (exp H * exp (Q+Q) * exp ((t*x) • M)) := by
  let U := exp ((1/2:ℝ) • H)
  let F := exp ((t*x) • M)
  have hu : Uᵀ = U := by
    rw [show U = exp ((1/2:ℝ) • H) from rfl,← Matrix.exp_transpose,Matrix.transpose_smul,hh]
  have hs : U * U = exp H := by
    unfold U
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul]
    norm_num
  have hf : Commute U F := ((hc.smul_left ((1:ℝ)/2)).smul_right (t*x)).exp
  rw [energy_context _ _ _ _ _ hm]
  change trace ((exp Q * U)ᵀ * (exp Q * U) * F) = _
  rw [Matrix.transpose_mul,hu,← Matrix.exp_transpose,hq,
    ← Matrix.mul_assoc,Matrix.mul_assoc U (exp Q),← Matrix.exp_add_of_commute _ _ (Commute.refl _),
    Matrix.mul_assoc _ U F,hf.eq,← Matrix.mul_assoc,trace_mul_cycle,
    ← Matrix.mul_assoc,hs]

namespace Network
variable (b : Network J Ω n)

def rows (S : Finset J) : Finset (Finset J × (J → Ω)) :=
  S.powerset ×ˢ univ

def rowWeight (S : Finset J) (p : ℝ) (i : Finset J × (J → Ω)) :=
  bern S p i.1 * b.draw.joint i.2

omit [Fintype n] [DecidableEq n] in
theorem mass (S : Finset J) (p : ℝ) : ∑ i ∈ rows S, b.rowWeight S p i = 1 := by
  rw [rows,sum_product]
  simp only [rowWeight,← Finset.mul_sum,b.draw.joint_prob,mul_one,bern_sum]

omit [DecidableEq J] [Fintype n] [DecidableEq n] in
theorem row_nn (S : Finset J) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (i : Finset J × (J → Ω)) :
    0 ≤ b.rowWeight S p i :=
  mul_nonneg (bern_nn _ hp hp' _) (b.draw.joint_nn _)

def choice (i : Finset J × (J → Ω)) := b.actual (b.graph.isolated i.1) i.2


section Spin
variable {l : ℕ} (b : Network J Ω (X l → Bool))

def physical (β : ℝ) : Prop :=
  ∀ A, b.graph.Independent A → ∀ σ,
    Lee.ScaledHeat (b.actual A σ * exp ((1/2:ℝ) • spinH l β))

def ensemble (S : Finset J) {β p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hb : b.physical β) : Lee.Ensemble (X l) where
  Ω := Finset J × (J → Ω)
  rows := rows S
  w := b.rowWeight S p
  nn i _ := b.row_nn S hp hp' i
  mass := by
    obtain ⟨i,hi,hn⟩ := exists_ne_zero_of_sum_ne_zero ((b.mass S p).trans_ne one_ne_zero)
    exact ⟨i,hi,(b.row_nn S hp hp' i).lt_of_ne hn.symm⟩
  U i := b.choice i * exp ((1/2:ℝ) • spinH l β)
  valid i _ := hb _ (b.graph.isolated_independent _) _

theorem replicas_eq (S : Finset J) {β p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hb : b.physical β) (t x y : ℝ) :
    (b.ensemble S hp hp' hb).replicas t x y = b.joint S p
      (context (spinH l β) (spinM (X l)) t x) (context (spinH l β) (spinM (X l)) t y) := by
  simp only [Lee.Ensemble.replicas,ensemble,rowWeight,rows,choice,joint,Conflicts.activation,
    Draw.mean,pair,sum_product,Finset.mul_sum,Lee.Ensemble.halfField,context,Matrix.mul_assoc]
  exact sum_congr rfl fun A _ => sum_congr rfl fun σ _ => by ring

omit [Fintype J] [DecidableEq J] in
theorem raw_target (h : b.Valid) (S : Finset J) (β p t : ℝ) (D : SpinOp (X l))
    (hd : p • (∑ i ∈ S, b.Q i) + p • (∑ i ∈ S, b.Q i) = (-t) • D) (x : ℝ) :
    energy (b.target S p * context (spinH l β) (spinM (X l)) t x) = Axis.raw l β t D x := by
  have he : (p • (∑ i ∈ S, b.Q i))ᵀ = p • (∑ i ∈ S, b.Q i) := by
    simp only [Matrix.transpose_smul,Matrix.transpose_sum,h.sym]
  rw [target,energy_insert _ _ _ _ _ he (heat_symmetric l β) Lee.spinM_symm
    (spinH_commute l β),hd,Axis.raw,Axis.tilted_factor,trace_mul_comm,trace_mul_cycle']

theorem replica_bound (h : b.Valid) (S : Finset J) {d : ℕ} (hd : b.graph.Degree d)
    {p β T : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) (hdp : 12*(d:ℝ)*p ≤ 1)
    (hb : b.physical β) (hβ : 0 < β) (hT : 0 < T)
    (D : SpinOp (X l)) (hs : Dᵀ = D) (t : ℝ)
    (hq : p • (∑ i ∈ S, b.Q i) + p • (∑ i ∈ S, b.Q i) = (-t) • D) (x y : ℝ) :
    |Real.log ((b.ensemble S hp (by linarith) hb).replicas t x y / (part l β 0)^2) / T -
      (Real.log (Axis.raw l β t D x / part l β 0) / T +
       Real.log (Axis.raw l β t D y / part l β 0) / T)| ≤ b.loss S d p / T := by
  let C := context (spinH l β) (spinM (X l)) t
  have he (a : ℝ) : 0 < energy (b.target S p * C a) := by
    unfold C
    rw [b.raw_target h S β p t D hq]
    exact Axis.raw_pos hβ hs _ _
  have hm := b.log_joint h S hd hp hp' hdp (C x) (C y) (he x) (he y)
  have ht : 0 < b.joint S p (C x) (C y) := by
    refine lt_of_lt_of_le ?_ (b.joint_bound h S hd hp hp' hdp (C x) (C y)).1
    exact mul_pos (Real.exp_pos _) (mul_pos (he x) (he y))
  unfold C at hm ht
  rw [b.raw_target h S β p t D hq,b.raw_target h S β p t D hq] at hm
  have hz := part_zero l hβ
  rw [b.replicas_eq,Real.log_div ht.ne' (pow_pos hz _).ne',Real.log_pow,
    Real.log_div (Axis.raw_pos hβ hs _ _).ne' hz.ne',
    Real.log_div (Axis.raw_pos hβ hs _ _).ne' hz.ne',← add_div,← sub_div,abs_div,abs_of_pos hT]
  refine div_le_div_of_nonneg_right ?_ hT.le
  convert hm using 2
  push_cast
  ring

end Spin
end Network
end FTOD.Pack

end

noncomputable section
namespace FTOD.Pack
open Finset Matrix Axis
open scoped Classical Matrix.Norms.L2Operator

variable {l r : ℕ}

theorem T_norm (σ : Equiv.Perm (X l)) : ‖FSM.T σ‖ ≤ 1 := by
  have ht : (FSM.T σ)ᴴ = FSM.T σ⁻¹ := by
    rw [conjTranspose_eq_transpose_of_trivial]
    ext u v
    have he : u = v ∘ σ ↔ v = u ∘ (σ⁻¹ : Equiv.Perm (X l)) := by
      constructor
      · rintro rfl
        funext i
        simp
      · rintro rfl
        funext i
        simp
    simp only [Matrix.transpose_apply,FSM.T,he]
  have hid : FSM.T (1 : Equiv.Perm (X l)) = 1 := by
    ext u v
    simp [FSM.T,Matrix.one_apply,eq_comm]
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self (FSM.T σ)
  rw [ht,FSM.T_mul,inv_mul_cancel,hid,norm_one] at hh
  nlinarith only [hh]

def project (r n : ℕ) (x : X (r+n)) : Pulse.Box r →ₗ[ℝ] SpinOp (X (r+n)) where
  toFun y := FSM.T (Equiv.addRight x) * Pulse.read r n y * FSM.T (Equiv.addRight x)⁻¹
  map_add' a b := by rw [map_add,mul_add,add_mul]
  map_smul' a b := by rw [map_smul,Matrix.mul_smul,Matrix.smul_mul]; rfl

theorem project_norm (r n : ℕ) (x : X (r+n)) (y : Pulse.Box r) :
    ‖project r n x y‖ ≤ ‖y‖ := by
  unfold project
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (T_norm _)).trans ?_)
  exact (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (T_norm _)).trans (Pulse.read_norm _ _))

theorem project_target (r n : ℕ) (x : X (r+n)) (δ : ℝ) :
    project r n x (δ • Pulse.target r) = tileQ (boxSites r (r+n)) δ x := by
  change FSM.T (Equiv.addRight x) * Pulse.read r n _ * FSM.T (Equiv.addRight x)⁻¹ = _
  rw [map_smul,tileQ_read]

section
variable {n : ℕ} {ε : ℝ} {S : Set (Pulse.Box r)}
  (m : Pulse.Mixture S (Pulse.target r) ε)
  (D G : Finset (X (r+n))) (W : G → m.ι → SpinOp (X (r+n)))
  (U : Finset ↥G → (G → m.ι) → SpinOp (X (r+n)))

def tiled : letI := m.index; Network ↥G m.ι (X (r+n) → Bool) :=
  letI := m.index
  { graph := tileGraph D G
    draw := drawOf m
    Q := fun i => tileQ (boxSites r (r+n)) m.δ i
    D := W
    actual := U
    ρ := 4*(m.δ*ε)
    u := m.δ*((boxSites r (r+n)).card:ℝ)
    v := m.δ*ε }

theorem tiled_rates (ht : scaleCost (boxSites r (r+n)).card * ε ≤ 1) :
    letI := m.index
    let b := tiled m D G W U
    Rates b.ρ b.u b.v m.δ ε (boxSites r (r+n)).card :=
  ⟨m.pos,m.small,ht,Nat.cast_nonneg _,rfl,rfl,mul_nonneg m.pos.le (m.pos.le.trans m.small),le_rfl⟩

theorem tile_separate {B : Finset (X (r+n))} (hB : B ⊆ D)
    (hW : ∀ (x : G) a, Patch.Supported (slide D x) (W x a)) (i j : G)
    (hne : i ≠ j) (ha : j ∉ (tileGraph D G).nbr i) (a : m.ι) :
    Commute (tileQ B m.δ i) (W j a) := by
  apply tileQ_separate hB hne ha
  intro x hx y hy
  apply hW
  intro p hp q hq
  exact Patch.trans_comm (fun e => hx (e ▸ hp)) (fun e => hy (e ▸ hp))
    (fun e => hx (e ▸ hq)) (fun e => hy (e ▸ hq))

theorem tile_budget (hκ : m.δ*ε ≤ 1)
    (hw : ∀ x a, ‖W x a‖ ≤ 1)
    (he : ∀ x a, ‖W x a-project r n x (m.u a)‖ ≤ m.δ*ε) (x : G) :
    letI := m.index
    Budget (drawOf m) (W x) (tileQ (boxSites r (r+n)) m.δ x.val)
      (4*(m.δ*ε)) (m.δ*(boxSites r (r+n)).card) := by
  exact projected_budget m (project r n x.val) (project_norm r n x.val) (W x)
    (tileQ (boxSites r (r+n)) m.δ x.val)
    (project_target r n x.val m.δ) (tileQ_norm (boxSites r (r+n)) x.val m.pos.le)
    hκ (hw x) (he x)

theorem tiled_valid
    (ht : scaleCost (boxSites r (r+n)).card * ε ≤ 1)
    (hG : Tiling (boxSites r (r+n)) G) (hD : boxSites r (r+n) ⊆ D)
    (hW : ∀ (x : G) a, Patch.Supported (slide D x) (W x a))
    (hw : ∀ x a, ‖W x a‖ ≤ 1)
    (he : ∀ x a, ‖W x a-project r n x (m.u a)‖ ≤ m.δ*ε)
    (hs : letI := m.index; (tiled m D G W U).Planned) :
    letI := m.index
    (tiled m D G W U).Valid := by
  let _ := m.index
  have h := tiled_rates m D G W U ht
  exact Network.valid_of_plan (tiled m D G W U) h (tile_budget m G W h.kappa hw he)
    (fun i => tileQ_symm (boxSites r (r+n)) m.δ i.val)
    (hG.commute m.δ) (tile_separate m D G W hD hW) hs

end
end FTOD.Pack

end

noncomputable section
namespace FTOD.Pack
open Finset Axis
open scoped Classical Matrix.Norms.L2Operator

variable {l : ℕ} {Ω : Type} [Fintype Ω] {G B D : Finset (X l)}

def cellRate (B G : Finset (X l)) (β t x : ℝ) :=
  Real.log (raw l β t (quad B G) x / part l β 0) / (t * (V l:ℝ))

namespace Network
variable (b : Network ↥G Ω (X l → Bool)) {δ ε β p : ℝ}

private theorem centers_bound (G : Finset (X l)) :
    ((univ : Finset ↥G).card:ℝ) ≤ (V l:ℝ) := by
  rw [card_univ,Fintype.card_coe,← volume_card]
  exact Nat.cast_le.mpr G.card_le_univ

theorem tile_output (h : b.Valid) (hr : Rates b.ρ b.u b.v δ ε B.card)
    (hg : b.graph = tileGraph D G) (hq : ∀ i, b.Q i = tileQ B δ i)
    (hβ : 0 < β) (hb : b.physical β)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hpd : ((D.card^2:ℕ):ℝ)*p ≤ δ*ε)
    (x y : ℝ) :
    let t := 2*p*δ
    let a := b.ensemble univ hp.le (show p ≤ 1 by linarith) hb
    |Real.log (a.replicas t x y / (part l β 0)^2) / (t*(V l:ℝ)) -
      (cellRate B G β t x + cellRate B G β t y)| ≤ scaleCost B.card * ε := by
  have hdeg : b.graph.Degree (D.card^2) := hg.symm ▸ tileGraph_degree D G
  have hdp : 12 * ((D.card^2:ℕ):ℝ) * p ≤ 1 := by
    have he := hr.tiny
    unfold scaleCost at he
    have hh := hr.pos.trans_le hr.small
    have ht := mul_le_of_le_one_left hh.le (hr.small.trans hr.eps_le)
    linarith only [he,hpd,ht,mul_nonneg (sq_nonneg (B.card:ℝ)) hh.le]
  have he : p • (∑ i, b.Q i) + p • (∑ i, b.Q i) = (-(2*p*δ)) • quad B G := by
    simp_rw [hq]
    exact tileQ_replicas B G δ p
  have ht := mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) hp) hr.pos) (volume_pos l)
  exact (b.replica_bound h univ hdeg hp.le hp' hdp hb hβ ht _ (quad_transpose B G)
    (2*p*δ) he x y).trans (b.scaled_loss hr hp univ (D.card^2) hpd (volume_pos l)
      (centers_bound G))

end Network

theorem pick_activation (d : ℕ) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1/2 ∧ (d:ℝ)*p ≤ δ*ε := by
  let p := min (1/2) (δ*ε / ((d:ℝ)+1))
  have hp : 0 < p := lt_min (by norm_num) (by positivity)
  refine ⟨p,hp,min_le_left _ _,?_⟩
  have hh : p ≤ δ*ε / ((d:ℝ)+1) := min_le_right _ _
  linarith only [hp,(le_div_iff₀ (by positivity)).mp hh]

end FTOD.Pack

end
