import Conjectures.TriangleLogSaving.Da09.Solve
import Conjectures.TriangleLogSaving.Da09.Pick

theorem Conjectures.TriangleLogSaving.Da09 : (open scoped Classical in
∀ K : ℕ, 1 ≤ K → ∃ N D : ℕ, 1024 ≤ N ∧ Even N ∧
let X := N/2
X ≤ D^2 ∧ 2*D < X ∧ 2^(K-1)*X ≤ D^2 ∧ D^2 < 2^K*X ∧
let I := (Finset.Icc 1 N).filter fun x => N ≤ 4*x ∧ 2*x < N
let R := I.filter fun x => (N-x).Prime ∧ N < x.minFac^3
let G := fun S : Finset ℕ => (S.filter Nat.Prime).card
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 D,
 (S.filter fun x => d ∣ x).card = (T.filter fun x => d ∣ x).card
let F := R.filter fun x => ¬∃ r : ℕ, r^2 = x
∃ S T : Finset ℕ, S ⊆ F ∧ T ⊆ F ∧ Disjoint S T ∧
 same S T ∧ S.card = K+1 ∧ T.card = K+1 ∧ G S = 1 ∧ G T = 0) := by
  classical
  intro K hk
  obtain ⟨Y,N,h,hy,hY,hn,hu,he,hh,hs,hm,ht,hg,hf,hl,hL,ha,hw,hp⟩ := Lad.pick K hk
  have hV : 1024 ≤ N := by omega
  have hh1 := (Lad.tone N (by omega)).1
  have hb : ((1 : ℕ):ℝ)*128*(Real.log Y)^3 ≤ Lad.sg N*h^2*Y := by
    rw [Nat.cast_one,one_mul,mul_assoc]
    exact hw.trans (le_mul_of_one_le_left (by positivity) hh1)
  obtain ⟨D,h2,hD,hD',S,T,hs,ht,hd,heq,hS,hT,gs,gt⟩ :=
    Lad.run hk hy hY hn hu he hh hs hm ht hf hl hL ha hp 1 hb hg
  have hX : N/2 ≤ D^2 :=
    (Nat.le_mul_of_pos_left _ (show 0 < 2^(K-1) by positivity)).trans hD
  rw [mul_one] at hS hT
  exact ⟨N,D,hV,he,hX,h2,hD,hD',S,T,hs,ht,hd,heq,hS,hT,gs,gt⟩
