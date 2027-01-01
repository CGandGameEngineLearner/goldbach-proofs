import Conjectures.EdgePublic.FerroTrueOrbitDensity.PatchSchedule
import Conjectures.EdgePublic.FerroTrueOrbitDensity.LeeSample
import Conjectures.EdgePublic.FerroTrueOrbitDensity.PackFinish
import Conjectures.EdgePublic.FerroTrueOrbitDensity.PackSingle

noncomputable section
namespace FTOD.Patch
open Lee Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator Classical

variable {l : ℕ} {g t : ℝ} {Y W : M l} {D : Finset (X l)}

structure PositiveStep (t : ℝ) (W : M l) : Prop where
  tangent : Lee.Tangent (t • W)
  sym : W.transpose = W

theorem PositiveStep.heat (h : PositiveStep t W) : Heat (exp (t • W)) :=
  Heat.of_tangent h.tangent (by rw [transpose_smul,h.sym])

theorem PositiveStep.add (h : PositiveStep t Y) (k : PositiveStep t W) : PositiveStep t (Y+W) :=
  ⟨by rw [smul_add];exact h.tangent.add k.tangent,by rw [transpose_add,h.sym,k.sym]⟩

theorem zero_step (t : ℝ) : PositiveStep t (0 : M l) :=
  ⟨by rw [smul_zero];exact tangent_zero,transpose_zero⟩

theorem swap_step (x y : X l) (ht : 0 ≤ t) {c : ℝ} (hc : 0 ≤ c) :
    PositiveStep t (c • trans x y) :=
  ⟨by rw [smul_smul];exact tangent_swap x y (mul_nonneg ht hc),
    by rw [transpose_smul,trans,FSM.T_transpose (Equiv.swap_mul_self _ _)]⟩

theorem blue_step (ht : 0 ≤ t) (h : Blue D W) : PositiveStep t W := by
  rcases h with rfl|⟨x,_,y,_,rfl⟩
  · exact zero_step _
  simpa only [one_smul] using swap_step x y ht zero_le_one

theorem ham_step (ht : 0 ≤ t) (hg : 0 ≤ g) (U : Finset (Bonds l)) :
    PositiveStep t (ham g U) := by
  rw [ham,smul_sum]
  constructor
  · rw [smul_sum]
    exact Tangent.sum _ (fun i _ => (swap_step i.1 (FSM.tip i) ht hg).tangent)
  · rw [transpose_sum]
    exact sum_congr rfl fun i _ => (swap_step i.1 (FSM.tip i) ht hg).sym

theorem kick_step {J : Type} (I : Finset J) (Z : J → M l) (E : J → Finset (X l))
    (ht : 0 ≤ t) (hg : 0 ≤ g)
    (hk : ∀ i ∈ I, Kick g (E i) (Z i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (E i) (E j))
    (U : Finset (Bonds l)) (hu : ∀ i ∈ I, internal (E i) ⊆ U) :
    PositiveStep t (ham g U + ∑ i ∈ I, Z i) := by
  induction I using Finset.induction_on generalizing U with
  | empty => rw [sum_empty,add_zero]; exact ham_step ht hg _
  | @insert i I hi ih =>
    obtain ⟨A,B,hA,hB,he⟩ := hk i (mem_insert_self _ _)
    have hh := ih (fun j hj => hk j (mem_insert_of_mem hj))
      (fun j hj k he => hd j (mem_insert_of_mem hj) k (mem_insert_of_mem he))
    rw [sum_insert hi,he,add_comm (A+B),← add_assoc,← add_assoc]
    apply PositiveStep.add _ (blue_step ht hB)
    rcases hA with rfl|⟨e,h₁,a,_,ha,rfl⟩
    · rw [add_zero]
      exact hh U (fun j hj => hu j (mem_insert_of_mem hj))
    have h₂ : e ∈ U := hu i (mem_insert_self _ _) h₁
    have h₃ : ∀ j ∈ I, internal (E j) ⊆ U.erase e := by
      intro j hj b hb
      refine mem_erase.mpr ⟨?_,hu j (mem_insert_of_mem hj) hb⟩
      rintro rfl
      exact disjoint_left.mp (hd i (mem_insert_self _ _) j (mem_insert_of_mem hj)
        (by rintro rfl;contradiction)) ((internal_iff _).mp h₁).1 ((internal_iff _).mp hb).1
    have aux : ham g U = ham g (U.erase e) + g • edge e := by
      unfold ham
      rw [← smul_add,sum_erase_add _ _ h₂]
    rw [aux,add_right_comm _ (g • edge e),add_assoc,← add_smul]
    exact (hh _ h₃).add (swap_step e.1 (FSM.tip e) ht
      (by linarith [(abs_le.mp ha).1] : 0 ≤ g+a))

theorem joint_heat {J : Type} (I : Finset J) (Z : J → M l) (E : J → Finset (X l))
    (ht : 0 ≤ t) (hg : 0 ≤ g)
    (hk : ∀ i ∈ I, Kick g (E i) (Z i))
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (E i) (E j)) :
    Heat (exp (t • (ham g univ + ∑ i ∈ I, Z i))) :=
  (kick_step I Z E ht hg hk hd univ fun _ _ => subset_univ _).heat

end FTOD.Patch

end

noncomputable section
namespace FTOD.Patch
open Pack Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator Classical

/-- The activation probability is chosen before the ambient size. -/
structure Choice (r : ℕ) (g ε : ℝ) where
  T : ℝ
  m : Pulse.Mixture (Pulse.Controls r g T) (Pulse.target r) ε
  N : ℕ
  p : ℝ
  time : 0 < T
  half : T ≤ 1/2
  mild : short g T
  tiny : 4*(Real.exp 2 * 4)*T ≤ 1
  decay : toll N ≤ m.δ*ε/2
  pos : 0 < p
  cap : p ≤ 1/2
  setup : ∀ n, ∃ D : Finset (X (r+n)), boxSites r (r+n) ⊆ D ∧
    (((halo D N).card^2:ℕ):ℝ) * p ≤ m.δ*ε ∧
    ∃ w : m.ι → Plan (r+n), ∀ i, Legal g D (w i) ∧ duration (w i) = T ∧
      run (ham g univ) (w i) * exp ((-T) • ham g univ) = 1 + m.increment n i

theorem choose (r : ℕ) {g ε : ℝ} (hg : 0 < g) (he : 0 < ε) :
    Nonempty (Choice r g ε) := by
  obtain ⟨T,hT,hl,hg',ht⟩ := tiny_time g
  obtain ⟨m⟩ := Pulse.pulse_mixture r hg hT he
  obtain ⟨N,hN⟩ := toll_small (half_pos (mul_pos m.pos he))
  obtain ⟨K,hK⟩ := uniform_program m
  obtain ⟨p,hp,hc,hv⟩ := pick_activation ((13^N*K)^2) m.pos he
  refine ⟨⟨T,m,N,p,hT,hl,hg',ht,hN,hp,hc,fun n => ?_⟩⟩
  obtain ⟨D,hD,hk,hw⟩ := hK n
  refine ⟨D,hD,?_,hw⟩
  have h := (halo_le D N).trans (Nat.mul_le_mul_left _ hk)
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.pow_le_pow_left h 2)) hp.le).trans hv

variable {r : ℕ} {g ε : ℝ} (c : Choice r g ε)

def Choice.test := 2*c.p*c.m.δ

theorem Choice.test_pos : 0 < c.test := mul_pos (mul_pos (by norm_num) c.pos) c.m.pos

theorem Choice.test_le : c.test ≤ ε := by
  have h : 2 * c.p ≤ 1 := by linarith [c.cap]
  exact (mul_le_of_le_one_left c.m.pos.le h).trans c.m.small

theorem Choice.tolerance : toll c.N ≤ c.m.δ*ε :=
  c.decay.trans (half_le_self (mul_nonneg c.m.pos.le (c.m.pos.le.trans c.m.small)))

end FTOD.Patch

end
