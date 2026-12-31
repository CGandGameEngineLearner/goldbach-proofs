import Mathlib

theorem e6c_cubic (R : Type) [CommRing R] (A B C : Matrix (Fin 3) (Fin 3) R) :
    (A.adjugate - B * C).adjugate - (C.adjugate - A * B) * (B.adjugate - C * A) =
      (A.det + B.det + C.det - (A * B * C).trace) • A := by
  have adj : ∀ X : Matrix (Fin 3) (Fin 3) R, X.adjugate =
      !![X 1 1 * X 2 2 - X 1 2 * X 2 1, X 0 2 * X 2 1 - X 0 1 * X 2 2, X 0 1 * X 1 2 - X 0 2 * X 1 1;
        X 1 2 * X 2 0 - X 1 0 * X 2 2, X 0 0 * X 2 2 - X 0 2 * X 2 0, X 0 2 * X 1 0 - X 0 0 * X 1 2;
        X 1 0 * X 2 1 - X 1 1 * X 2 0, X 0 1 * X 2 0 - X 0 0 * X 2 1, X 0 0 * X 1 1 - X 0 1 * X 1 0] := by
    intro X
    rw [Matrix.adjugate_fin_three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have mul : ∀ (X Y : Matrix (Fin 3) (Fin 3) R) i j,
      (X * Y) i j = X i 0 * Y 0 j + X i 1 * Y 1 j + X i 2 * Y 2 j := fun X Y i j => by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
  rw [adj (A.adjugate - B * C), adj A, adj B, adj C, Matrix.det_fin_three,
    Matrix.det_fin_three, Matrix.det_fin_three, Matrix.trace_fin_three]
  ext i j
  rw [Matrix.smul_apply, Matrix.sub_apply, mul, smul_eq_mul]
  simp only [mul, Matrix.sub_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring


theorem Conjectures.Liuxiv.V1E6CubicWeightChart : (∀ (R : Type) [CommRing R],
  let M := Matrix (Fin 3) (Fin 3) R
  let N := fun A B C : M => A.det + B.det + C.det - (A*B*C).trace
  let D := fun A B C : M => A.adjugate - B*C
  (∀ A B C : M, D (D A B C) (D C A B) (D B C A) = N A B C • A) ∧
  ∀ (u v : Fin 2 → R) (b : Matrix (Fin 2) (Fin 3) R)
    (c : Matrix (Fin 3) (Fin 2) R),
    ∃! x : M × M × M,
      let A := x.1
      let B := x.2.1
      let C := x.2.2
      A 0 0 = 1 ∧ (∀ i : Fin 2, A 0 i.succ = u i ∧ A i.succ 0 = v i) ∧
      (∀ (i : Fin 2) (j : Fin 3), B i.succ j = b i j ∧ C j i.succ = c j i) ∧
      D A B C = 0 ∧ D B C A = 0 ∧ D C A B = 0 ∧ N A B C = 0) := by
  intro R _ M N D
  have adj : ∀ X : Matrix (Fin 3) (Fin 3) R, X.adjugate =
      !![X 1 1 * X 2 2 - X 1 2 * X 2 1, X 0 2 * X 2 1 - X 0 1 * X 2 2, X 0 1 * X 1 2 - X 0 2 * X 1 1;
        X 1 2 * X 2 0 - X 1 0 * X 2 2, X 0 0 * X 2 2 - X 0 2 * X 2 0, X 0 2 * X 1 0 - X 0 0 * X 1 2;
        X 1 0 * X 2 1 - X 1 1 * X 2 0, X 0 1 * X 2 0 - X 0 0 * X 2 1, X 0 0 * X 1 1 - X 0 1 * X 1 0] := by
    intro X
    rw [Matrix.adjugate_fin_three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have mul : ∀ (X Y : Matrix (Fin 3) (Fin 3) R) i j,
      (X * Y) i j = X i 0 * Y 0 j + X i 1 * Y 1 j + X i 2 * Y 2 j := fun X Y i j => by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
  have hD : ∀ A B C, D A B C = A.adjugate - B * C := fun _ _ _ => rfl
  have hN : ∀ A B C, N A B C = A.det + B.det + C.det - (A * B * C).trace := fun _ _ _ => rfl
  constructor
  · exact fun A B C => e6c_cubic R A B C
  · intro u v b c
    let P : Fin 2 → Fin 2 → R := fun i j => b i 0 * c 0 j + b i 1 * c 1 j + b i 2 * c 2 j
    let A0 : M := !![1, u 0, u 1; v 0, P 1 1 + u 0 * v 0, u 1 * v 0 - P 0 1;
      v 1, u 0 * v 1 - P 1 0, P 0 0 + u 1 * v 1]
    let B0 : M := !![c 1 0 * c 2 1 - c 1 1 * c 2 0 - u 0 * b 0 0 - u 1 * b 1 0,
        c 0 1 * c 2 0 - c 0 0 * c 2 1 - u 0 * b 0 1 - u 1 * b 1 1,
        c 0 0 * c 1 1 - c 0 1 * c 1 0 - u 0 * b 0 2 - u 1 * b 1 2;
      b 0 0, b 0 1, b 0 2; b 1 0, b 1 1, b 1 2]
    let C0 : M := !![b 0 1 * b 1 2 - b 0 2 * b 1 1 - c 0 0 * v 0 - c 0 1 * v 1, c 0 0, c 0 1;
      b 0 2 * b 1 0 - b 0 0 * b 1 2 - c 1 0 * v 0 - c 1 1 * v 1, c 1 0, c 1 1;
      b 0 0 * b 1 1 - b 0 1 * b 1 0 - c 2 0 * v 0 - c 2 1 * v 1, c 2 0, c 2 1]
    refine ⟨(A0, B0, C0), ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i <;> exact ⟨rfl, rfl⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> exact ⟨rfl, rfl⟩
    · change D A0 B0 C0 = 0
      rw [hD, adj]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul, A0, B0, C0, P] <;> ring
    · change D B0 C0 A0 = 0
      rw [hD, adj]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul, A0, B0, C0, P] <;> ring
    · change D C0 A0 B0 = 0
      rw [hD, adj]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul, A0, B0, C0, P] <;> ring
    · change N A0 B0 C0 = 0
      rw [hN, Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three,
        Matrix.trace_fin_three]
      simp [mul, A0, B0, C0, P]
      ring
    · rintro ⟨A, B, C⟩ ⟨h1, h2, h3, e1, e2, e3, -⟩
      have a00 : A 0 0 = 1 := h1
      have a01 : A 0 1 = u 0 := (h2 0).1
      have a02 : A 0 2 = u 1 := (h2 1).1
      have a10 : A 1 0 = v 0 := (h2 0).2
      have a20 : A 2 0 = v 1 := (h2 1).2
      have b1 : ∀ j, B 1 j = b 0 j := fun j => (h3 0 j).1
      have b2 : ∀ j, B 2 j = b 1 j := fun j => (h3 1 j).1
      have c1 : ∀ j, C j 1 = c j 0 := fun j => (h3 0 j).2
      have c2 : ∀ j, C j 2 = c j 1 := fun j => (h3 1 j).2
      have f1 : ∀ i j, A.adjugate i j - (B * C) i j = 0 := fun i j => congrFun (congrFun e1 i) j
      have f2 : ∀ i j, B.adjugate i j - (C * A) i j = 0 := fun i j => congrFun (congrFun e2 i) j
      have f3 : ∀ i j, C.adjugate i j - (A * B) i j = 0 := fun i j => congrFun (congrFun e3 i) j
      simp only [adj, mul] at f1 f2 f3
      have g11 := f1 1 1
      have g12 := f1 1 2
      have g21 := f1 2 1
      have g22 := f1 2 2
      have p0 := f2 0 0
      have p1 := f2 1 0
      have p2 := f2 2 0
      have q0 := f3 0 0
      have q1 := f3 0 1
      have q2 := f3 0 2
      simp [a00, a01, a02, a10, a20, b1, b2, c1, c2] at g11 g12 g21 g22 p0 p1 p2 q0 q1 q2
      have hA : A = A0 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [A0, P, a00, a01, a02, a10, a20]
        · linear_combination g22
        · linear_combination -g12
        · linear_combination -g21
        · linear_combination g11
      have hB : B = B0 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [B0, b1, b2]
        · linear_combination -q0
        · linear_combination -q1
        · linear_combination -q2
      have hC : C = C0 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [C0, c1, c2]
        · linear_combination -p0
        · linear_combination -p1
        · linear_combination -p2
      rw [hA, hB, hC]
