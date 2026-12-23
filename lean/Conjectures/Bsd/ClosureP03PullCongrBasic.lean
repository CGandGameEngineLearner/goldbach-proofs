import Mathlib
import Conjectures.Goldbach.BsdClosureExportTowerV2

theorem Conjectures.Bsd.ClosureP03PullCongrBasic : (∀ (T : Conjectures.Bsd.SeedEcTower.Tower) [T.BasicLaws] (P Q : Conjectures.Bsd.SeedEcTower.QMat ℕ ℕ) (W : Conjectures.Bsd.SeedEcTower.HMat ℕ) (s : T.A), P.Allowed → Q.Allowed → s ∈ T.H W → W.mat * P = W.mat * Q → T.pull P s = T.pull Q s) := by
  classical
  open Conjectures.Bsd.SeedEcTower in
    intro T inst P Q W s hp hq hs h
    obtain ⟨I₁,h₁⟩ := P.exists_cols
    obtain ⟨I₂,h₂⟩ := Q.exists_cols
    let I := I₁ ∪ I₂
    have pI : P.Cols I := fun _ _ nz => Finset.mem_union_left _ (h₁ nz)
    have qI : Q.Cols I := fun _ _ nz => Finset.mem_union_right _ (h₂ nz)
    let D : QMat ℕ ℕ := QMat.diagId I
    have gd : D.Allowed := QMat.Graded.diagId I
    have cd (M : QMat ℕ ℕ) (m : M.Cols I) : M * D = M := by
      apply QMat.ext
      intro i j
      rw [QMat.mul_apply_of_cols m]
      by_cases hj : j ∈ I
      · rw [Finset.sum_eq_single_of_mem j hj]
        · simp [D,QMat.diagId_apply,hj]
        · intro z _ hz
          simp [D,QMat.diagId_apply,hz]
      · rw [m.eq_zero hj i]
        exact Finset.sum_eq_zero (fun z hz => by
          have ne : z ≠ j := fun a => hj (a ▸ hz)
          simp [D,QMat.diagId_apply,ne])
    let f (i : ℕ) := i + 2*(I.sup id+1)
    have inj : Function.Injective f := by intro i j h';unfold f at h';omega
    have off (i : ℕ) : f i ∉ I := by
      intro hi
      have b : f i ≤ I.sup id := Finset.le_sup (f := id) hi
      unfold f at b
      omega
    let A : QMat ℕ ℕ := QMat.of (fun i j => if i ∈ I ∧ f i = j then 1 else 0)
      ⟨I,I.image f, by
        intro i j nz
        split at nz
        · next hh => exact ⟨hh.1,Finset.mem_image.mpr ⟨i,hh⟩⟩
        · contradiction⟩
    have ga : A.Allowed := by
      constructor
      · intro i j nz
        simp only [A,QMat.of_apply] at nz
        split at nz
        · next hh => rw [← hh.2];simp [color,f,Nat.add_mod]
        · contradiction
      · intro i j
        simp only [A,QMat.of_apply]
        split
        · exact one_mem _
        · exact zero_mem _
    have action (B : QMat ℕ ℕ) (i j : ℕ) :
        (A * B) i j = if i ∈ I then B (f i) j else 0 := by
      rw [QMat.mul_apply]
      rw [finsum_eq_sum_of_support_subset _ (s := {f i}) (by
        intro k hk
        by_contra nz
        have ne : f i ≠ k := fun e => nz (by simp [e])
        exact hk (by simp [A, ne]))]
      by_cases hi : i ∈ I <;> simp [A, hi]
    have ad : A * D = 0 := by
      apply QMat.ext
      intro i j
      rw [action]
      simp [D,QMat.diagId_apply,off]
    have aa : A * A.adj = D := by
      apply QMat.ext
      intro i j
      rw [action]
      by_cases e : i = j
      · subst j;by_cases hi : i ∈ I <;> simp [D,QMat.diagId_apply,A,hi]
      · have hn : f j ≠ f i := fun he => e (inj he).symm
        simp [D,QMat.diagId_apply,e,A,hn]
    have dz : D * A.adj = 0 := by
      have hh := congrArg QMat.adj ad
      have dd : D.adj = D := (HMat.diagId I).adj_mat
      simpa only [QMat.adj_mul,dd,QMat.adj_zero] using hh
    let M := P + (Q-P)*A
    have gm : M.Allowed := hp.add ((hq.sub hp).mul ga)
    have md : M * D = P := by
      unfold M
      rw [QMat.add_mul,cd _ pI,QMat.mul_assoc,ad,QMat.mul_zero,add_zero]
    have wm : W.mat * M = W.mat * P := by
      unfold M
      rw [QMat.mul_add, ← QMat.mul_assoc, QMat.mul_sub, h,sub_self,QMat.zero_mul,add_zero]
    have mw : M.adj * W.mat = P.adj * W.mat := by
      simpa only [QMat.adj_mul, HMat.adj_mat_simp] using congrArg QMat.adj wm
    have lift : W.pull M = W.pull P := by
      apply HMat.ext
      rw [HMat.mat_pull,HMat.mat_pull,mw,QMat.mul_assoc,wm,QMat.mul_assoc]
    have supp : (W.pull M).On I := by
      rw [lift]
      exact ⟨(pI.adj.mul W.mat).mul P,pI.mul (P.adj * W.mat)⟩
    have proj := T.pull_diagId supp (T.pull_mem gm hs)
    rw [T.pull_pull gd gm,md] at proj
    let N := D + A.adj
    have gn : N.Allowed := gd.add ga.adj
    have mn : M * N = Q := by
      have zz : P * A.adj = 0 := by
        calc
          _ = P * D * A.adj := by rw [cd _ pI]
          _ = 0 := by rw [QMat.mul_assoc,dz,QMat.mul_zero]
      unfold N
      rw [QMat.mul_add,md]
      unfold M
      rw [QMat.add_mul,zz,zero_add,QMat.mul_assoc,aa,QMat.sub_mul,cd _ qI,cd _ pI]
      abel
    have pn : P * N = P := by
      unfold N
      rw [QMat.mul_add,cd _ pI]
      conv_lhs => rhs;lhs;rw [← cd P pI]
      rw [QMat.mul_assoc,dz,QMat.mul_zero,add_zero]
    have hh := congrArg (T.pull N) proj
    rw [T.pull_pull gn hp,T.pull_pull gn gm,mn,pn] at hh
    exact hh
