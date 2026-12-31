import Mathlib

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem Conjectures.Liuxiv.V1TensorFibreIdempotents : (∀ (G k R : Type) [Group G] [Fintype G] [Field k] [CommRing R] [Algebra k R]
  (A : ∀ (I : Type) [Fintype I] [DecidableEq I], (G →* Matrix I I k) → Matrix I I R),
  let ext := fun {I J : Type} (u : Matrix I J k) => u.map (algebraMap k R)
  ((∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (p : G →* Matrix I I k) (q : G →* Matrix J J k) (u : Matrix J I k),
      (∀ g, u * p g = q g * u) → ext u * A I p = A J q * ext u) ∧
    A (Fin 1) 1 = 1 ∧
    (∀ (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (p : G →* Matrix I I k) (q : G →* Matrix J J k)
      (t : G →* Matrix (I × J) (I × J) k),
      (∀ g, t g = Matrix.kronecker (p g) (q g)) →
        A (I × J) t = Matrix.kronecker (A I p) (A J q))) ↔
    ∃! e : G → R, (∑ g, e g) = 1 ∧
      (∀ g, e g * e g = e g) ∧ (∀ g h, g ≠ h → e g * e h = 0) ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I] (p : G →* Matrix I I k),
        A I p = ∑ g, e g • ext (p g)) := by
  classical
  intro G k R _ _ _ _ _ A ext
  let P : G →* Matrix G G k :=
    { toFun := fun g => Matrix.of fun i j => if i = g*j then 1 else 0
      map_one' := by ext i j; simp [Matrix.one_apply]
      map_mul' := by
        intro g h
        ext i j
        simp [Matrix.mul_apply,mul_ite,mul_assoc] }
  have reg (g i j : G) : P g i j = if i = g*j then 1 else 0 := rfl
  let e : G → R := fun g => A G P g 1
  have col (c : G → R) (h : A G P = ∑ g, c g • ext (P g)) : c = e := by
    funext g
    unfold e
    rw [h]
    simp [Matrix.sum_apply,ext,reg,apply_ite]
  constructor
  · rintro ⟨hn,h1,ht⟩
    have formula (I : Type) [Fintype I] [DecidableEq I] (p : G →* Matrix I I k) :
        A I p = ∑ g, e g • ext (p g) := by
      ext i j
      let u : Matrix I G k := Matrix.of fun i g => p g i j
      have hu (g : G) : u * P g = p g * u := by
        ext a b
        simp [Matrix.mul_apply,u,reg,mul_ite,map_mul]
      have h := congrArg (fun Z : Matrix I G R => Z i 1) (hn G I P p u hu)
      simp only [Matrix.mul_apply,ext,Matrix.map_apply,u,Matrix.of_apply,map_one,
        Matrix.one_apply,apply_ite,map_zero,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
        Finset.mem_univ,if_true] at h
      rw [← h]
      simp only [Matrix.sum_apply,Matrix.smul_apply,ext,Matrix.map_apply,e,smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have se : (∑ g, e g) = 1 := by
      have h := congrArg (fun Z : Matrix (Fin 1) (Fin 1) R => Z 0 0)
        (h1.symm.trans (formula (Fin 1) 1))
      simpa [Matrix.sum_apply,ext] using h.symm
    let Q : G →* Matrix (G × G) (G × G) k :=
      { toFun := fun g => Matrix.kronecker (P g) (P g)
        map_one' := by simp [Matrix.one_kronecker_one]
        map_mul' := by intro g h; rw [map_mul]; exact Matrix.mul_kronecker_mul (P g) (P h) (P g) (P h) }
    have hh (g h : G) : e g * e h = if g = h then e g else 0 := by
      have z := (ht G G P P Q (fun _ => rfl)).symm.trans (formula (G × G) Q)
      have a := congrArg (fun Z : Matrix (G × G) (G × G) R => Z (g,h) (1,1)) z
      change e g * e h = _
      refine a.trans ?_
      simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,ext,Matrix.map_apply]
      rw [Finset.sum_eq_single g]
      · change e g * algebraMap k R (P g g 1 * P g h 1) = _
        by_cases eq : g = h
        · subst h; simp [reg]
        · simp [reg,eq,Ne.symm eq]
      · intro z _ hz
        change e z * algebraMap k R (P z g 1 * P z h 1) = 0
        simp [reg,Ne.symm hz]
      · simp
    refine ⟨e,⟨se,fun g => by simpa using hh g g,fun g h hg => by simpa [hg] using hh g h,formula⟩,?_⟩
    exact fun c hc => col c (hc.2.2.2 G P)
  · rintro ⟨c,⟨se,hi,ho,h⟩,_⟩
    refine ⟨?_,?_,?_⟩
    · intro I J _ _ _ _ p q u hu
      rw [h,h,Matrix.mul_sum,Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro g _
      rw [Matrix.mul_smul,Matrix.smul_mul]
      congr 1
      exact (Matrix.map_mul (f := algebraMap k R) (L := u) (M := p g)).symm.trans
        ((congrArg (fun x => Matrix.map x (algebraMap k R)) (hu g)).trans Matrix.map_mul)
    · rw [h]
      ext i j
      have ex : i = j := Subsingleton.elim _ _
      subst j
      simpa [Matrix.sum_apply,ext] using se
    · intro I J _ _ _ _ p q t ht
      rw [h,h,h]
      ext ⟨i,j⟩ ⟨a,b⟩
      simp only [Matrix.kronecker,Matrix.kronecker_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
        ext,Matrix.map_apply,ht,map_mul]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.mul_sum,Finset.sum_eq_single g]
      · rw [mul_mul_mul_comm (c g),hi]
      · intro x _ hx
        rw [mul_mul_mul_comm (c g),ho g x (Ne.symm hx),zero_mul]
      · simp
