import Conjectures.EdgePublic.FerroTrueOrbitDensity.Frame
import Conjectures.EdgePublic.FerroTrueOrbitDensity.Translate

noncomputable section
namespace FTOD.Patch
open Pack Finset Matrix NormedSpace
open scoped Classical Matrix.Norms.L2Operator

variable {l : ℕ} {g T ε β : ℝ} {z : Plan l → ℝ → M l}

theorem full_mem (g : ℝ) (l : ℕ) : Supported (univ : Finset (X l)) (ham g univ) := by
  have he : internal (univ : Finset (X l)) = univ := by ext; simp [internal]
  rw [← he]
  exact ham_mem _ _

theorem original (zplay : PlayDrive z) {D : Finset (X l)} {p : Plan l}
    (h : Legal g D p) (ht : duration p = T) (ht' : 0 ≤ T) :
    ∃ F B, Evolution T (fun t => swing (T-t) (ham g univ) (z p t)) F B ∧
      F 0 = 1 ∧ F T = run (ham g univ) p * exp ((-T) • ham g univ) := by
  obtain ⟨Q,R,hQ,hf,_⟩ := zplay h _ univ (subset_univ _) (full_mem g l)
  rw [ht] at hQ hf
  rw [← hf]
  exact hQ.centerPath ht'

theorem restricted (zplay : PlayDrive z) {D E : Finset (X l)} {p : Plan l}
    (h : Legal g D p) (ht : duration p = T) (ht' : 0 ≤ T) (he : D ⊆ E) :
    ∃ Y P, Evolution T (fun t => swing (T-t) (ham g (internal E)) (z p t)) Y P ∧
      P T = 1 ∧ ∀ t ∈ Set.Icc 0 T, Supported E (Y t) ∧ Supported E (P t) := by
  obtain ⟨Q,R,hQ,_,hs⟩ := zplay h _ E he (ham_mem g E)
  rw [ht] at hQ hs
  exact hQ.cut ht' (ham_mem _ _) hs

structure CutState (g T κ : ℝ) (D E : Finset (X l)) (Z Y P : ℝ → M l)
    (increment : M l) : Prop where
  kick : ∀ t ∈ Set.Ico 0 T, Kick g D (Z t)
  path : Evolution T (fun t => swing (T-t) (ham g (internal E)) (Z t)) Y P
  ends : P T = 1
  supp : ∀ t ∈ Set.Icc 0 T, Supported E (Y t) ∧ Supported E (P t)
  small : ‖P 0 - 1‖ ≤ 1
  cost : ‖(P 0 - 1) - increment‖ ≤ κ

theorem localize (zl : LegalDrive z) (zp : PlayDrive z)
    {D E : Finset (X l)} {N : ℕ} {p : Plan l} {κ : ℝ} {U : M l}
    (ht : 0 ≤ T) (ht' : T ≤ 1) (hs : short g T) (hb : 4*(Real.exp 2 * 4)*T ≤ 1)
    (he : halo D N ⊆ E) (hk : 0 ≤ κ) (hc : toll N ≤ κ/2)
    (h : Legal g D p) (hd : duration p = T)
    (hu : run (ham g univ) p * exp ((-T) • ham g univ) = 1 + U) :
    ∃ Y P, CutState g T κ D E (z p) Y P U := by
  have hZ : ∀ t ∈ Set.Ico 0 T, Kick g D (z p t) := by rw [← hd];exact zl h
  obtain ⟨F,B,ha,hf,hF⟩ := original zp h hd ht
  obtain ⟨Y,P,hb',hp,hY⟩ := restricted zp h hd ht ((halo_mono D (Nat.zero_le _)).trans he)
  have h₁ := single_cut (Z := fun _ : Unit => z p) (E := fun _ => E) ()
    ht ht' hs hb hZ he hk hc ha hb' hf hp
  rw [hF,hu,add_sub_cancel_left] at h₁
  exact ⟨Y,P,hZ,hb',hp,hY,h₁.1,h₁.2⟩

theorem sum_swing {J : Type} (I : Finset J) (Z : J → ℝ → M l) (g T : ℝ) :
    (fun t => swing (T-t) (ham g univ) (∑ i ∈ I, Z i t)) =
      aggregate I (exactGen g T Z) := by
  funext t
  simp only [swing,aggregate,exactGen,Finset.mul_sum,Finset.sum_mul]


theorem simultaneous {J : Type} [DecidableEq J] {I : Finset J} {N : ℕ}
    {p : J → Plan l} {D E : J → Finset (X l)} {Y P : J → ℝ → M l}
    {increment : J → M l} {κ : ℝ}
    (zj : JointDrive z) (hb : 0 < β) (ht : 0 < T) (ht' : T ≤ 1/2)
    (hs : short (β/2) T) (hK : 4*(Real.exp 2 * 4)*T ≤ 1)
    (hv : toll N ≤ κ) (he : ∀ i ∈ I, halo (D i) N ⊆ E i)
    (hd : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (E i) (E j))
    (hp : ∀ i ∈ I, Legal (β/2) (D i) (p i))
    (hT : ∀ i ∈ I, duration (p i) = T)
    (h : ∀ i ∈ I, CutState (β/2) T κ (D i) (E i) (z (p i)) (Y i) (P i) (increment i)) :
    ∃ U, Nonempty (Schedule I U (fun i => P i 0 - 1) κ) ∧
      Lee.ScaledHeat (U * exp ((1/2:ℝ) • spinH l β)) := by
  have hi (i : J) (h : i ∈ I) : D i ⊆ E i :=
    (halo_mono _ (Nat.zero_le N)).trans (he i h)
  obtain ⟨Q,R,hQ,hp'⟩ := zj I (half_pos hb).le ht.le D p hp hT
    (fun i hii j hj hne => (hd i hii j hj hne).mono (hi i hii) (hi j hj))
  obtain ⟨F,B,hF,h₀,h₁⟩ := hQ.centerPath ht.le
  rw [sum_swing I (fun i => z (p i))] at hF
  refine ⟨_,?_,full_heat hb ht' hp'⟩
  exact schedule_of_paths (Z := fun i => z (p i)) (R := P) (Y := Y) ht.le
    (by linarith) hs hK hv he hd (fun i h' => (h i h').kick)
    (fun i h' t hx => ((h i h').supp t (Set.Ico_subset_Icc_self hx)).2)
    (fun i h' t hx => ((h i h').supp t (Set.Ico_subset_Icc_self hx)).1)
    (fun i h' => (h i h').path) (fun i h' => (h i h').ends)
    (fun i _ => (add_sub_cancel _ _).symm) hF h₀ h₁

end FTOD.Patch
