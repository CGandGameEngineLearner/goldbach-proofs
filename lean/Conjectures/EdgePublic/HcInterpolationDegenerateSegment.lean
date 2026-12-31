import Mathlib

theorem Conjectures.EdgePublic.HcInterpolationDegenerateSegment : (by
  classical
  exact (∀ (X R : Type*) [DecidableEq X] [Ring R] [StarRing R]
      (m D : ℕ), 0 < D →
    ∀ (V : Set X) (T : X ≃ X) (u : Rˣ)
      (a : X → X → Fin m → ℝ) (seg : X → X → ℝ → X)
      (p : X → R) (P : X → X → R),
    let φ : ℝ → ℝ := fun z =>
      let k : ℤ := Int.floor ((D : ℝ) * z)
      let r : ℝ := (D : ℝ) * z - (k : ℝ)
      ((1-r) * (k : ℝ)^2 + r * ((k : ℝ)+1)^2) / (D : ℝ)^2
    let δ : X → X → ℝ := fun B Y =>
      Finset.univ.sum (fun i : Fin m => (a B Y i)^2)
    let h : X → X → ℝ := fun B Y =>
      Finset.univ.sum (fun i : Fin m => φ (a B Y i))
    let E : ℝ := (m : ℝ) / (4 * (D : ℝ)^2)
    let q : X → X → R := fun B Y => p Y - p Y * P B Y
    (∀ A C, seg A C 0 = A ∧ seg A C 1 = C) →
    (∀ A C s t, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      seg A (seg A C t) s = seg A C (s*t)) →
    (∀ Y, T Y ∈ V ↔ Y ∈ V) →
    (∀ A C, δ A C = δ C A) →
    (∀ A, δ A A = 0) →
    (∀ A C, δ (T A) (T C) = δ A C) →
    (∀ B A C t, 0 ≤ t → t ≤ 1 →
      δ B (seg A C t) ≤ (1-t)*δ B A + t*δ B C - t*(1-t)*δ A C) →
    (∀ A B C D, δ A C + δ B D ≤ δ A B + δ B C + δ C D + δ D A) →
    (∀ B, B ∈ V → ∀ A C t, 0 ≤ t → t ≤ 1 →
      h B (seg A C t) ≤ (1-t)*h B A + t*h B C) →
    (∀ Y, Y ∈ V → p Y * p Y = p Y ∧ star (p Y) = p Y) →
    (∀ B Y, B ∈ V → Y ∈ V →
      P B Y * P B Y = P B Y ∧ star (P B Y) = P B Y ∧
      p Y * P B Y = P B Y * p Y) →
    star (u : R) = ((u⁻¹ : Rˣ) : R) →
    (∀ Y, Y ∈ V → p (T Y) = (u : R) * p Y * ((u⁻¹ : Rˣ) : R)) →
    (∀ B Y, B ∈ V → Y ∈ V → h (T B) (T Y) = h B Y) →
    (∀ B Y Z, B ∈ V → Y ∈ V → Z ∈ V → h B Z < h B Y → q B Y * p Z = 0) →
    (∀ B Y W, B ∈ V → Y ∈ V → W ∈ V →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ F : Finset X,
        (∀ Z ∈ F, Z ∈ V ∧ p Y * p Z * p W = p Y * p W) ∧
        (∀ t : ℝ, 0 ≤ t → t ≤ ε → ∃ c : X → ℝ,
          (∀ Z ∈ F, 0 ≤ c Z) ∧ F.sum c = 1 ∧
          h B (seg Y W t) = F.sum (fun Z => c Z * h B Z))) →
    (∀ z : ℝ, 0 ≤ φ z - z^2 ∧ φ z - z^2 ≤ 1 / (4 * (D : ℝ)^2)) ∧
    (∀ B Y, 0 ≤ h B Y - δ B Y ∧ h B Y - δ B Y ≤ E) ∧
    (∀ B Y, B ∈ V → Y ∈ V → q B Y * (u : R) * q B Y ≠ 0 →
      q B Y * p (T Y) ≠ 0 ∧
      ((u : R) * q B Y * ((u⁻¹ : Rˣ) : R)) * p Y ≠ 0 ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → h B Y ≤ h B (seg Y (T Y) t)) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 → h (T B) (T Y) ≤ h (T B) (seg (T Y) Y t)) ∧
      δ Y (T Y) ≤ 2 * δ B (T B) + 16 * E))) := by
  classical
  intro X R _ _ _ m D hD V T u a seg p P φ δ h E q
  intro hend hseg hV symm diag iso con quad cvx hp hP hu heq hi kill localh
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  have err (z : ℝ) : 0 ≤ φ z - z^2 ∧ φ z - z^2 ≤ 1/(4*(D:ℝ)^2) := by
    let r : ℝ := D*z-(⌊(D:ℝ)*z⌋:ℝ)
    have hr : 0 ≤ r := sub_nonneg.mpr (Int.floor_le _)
    have ht : r < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)
    have eq : φ z - z^2 = r*(1-r)/(D:ℝ)^2 := by
      dsimp only [φ,r]
      field_simp
      try simp only [Int.fract]
      ring
    rw [eq]
    refine ⟨div_nonneg (mul_nonneg hr (by linarith)) (sq_nonneg _),?_⟩
    field_simp
    nlinarith [sq_nonneg (2*r-1)]
  have bound (B Y : X) : 0 ≤ h B Y - δ B Y ∧ h B Y - δ B Y ≤ E := by
    dsimp [h,δ]
    rw [← Finset.sum_sub_distrib]
    refine ⟨Finset.sum_nonneg (fun i _ => (err _).1),?_⟩
    calc
      _ ≤ ∑ _ : Fin m, 1/(4*(D:ℝ)^2) := Finset.sum_le_sum (fun i _ => (err _).2)
      _ = E := by simp [E,div_eq_mul_inv]
  refine ⟨err,bound,?_⟩
  have increase (B Y W : X) (b : B ∈ V) (y : Y ∈ V) (w : W ∈ V) (d : R)
      (dy : d*p Y = d) (dw : d*p W ≠ 0)
      (lower : ∀ Z ∈ V, h B Z < h B Y → d*p Z = 0) :
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → h B Y ≤ h B (seg Y W t) := by
    intro t t0 t1
    obtain ⟨e,e0,e1,F,hF,hh⟩ := localh B Y W b y w
    obtain ⟨c,c0,c1,ch⟩ := hh (e*t) (mul_nonneg e0.le t0)
      (by simpa using mul_le_mul_of_nonneg_left t1 e0.le)
    have good (Z) (z : Z ∈ F) : h B Y ≤ h B Z := by
      by_contra! lt
      have zero := lower Z (hF Z z).1 lt
      have eq := congrArg (fun r => d*r) (hF Z z).2
      change d * (p Y * p Z * p W) = d * (p Y * p W) at eq
      rw [← mul_assoc,← mul_assoc,dy,zero,zero_mul,← mul_assoc,dy] at eq
      exact dw eq.symm
    have small : h B Y ≤ h B (seg Y W (e*t)) := by
      rw [ch]
      calc
        h B Y = ∑ Z ∈ F, c Z * h B Y := by rw [← Finset.sum_mul,c1,one_mul]
        _ ≤ _ := Finset.sum_le_sum fun Z z => mul_le_mul_of_nonneg_left (good Z z) (c0 Z z)
    have v := cvx B b Y (seg Y W t) e e0.le e1
    rw [hseg _ _ _ _ e0.le e1 t0 t1] at v
    apply le_of_mul_le_mul_left _ e0
    linarith only [v,small]
  intro B Y b y nz
  have tb := (hV B).mpr b
  have ty := (hV Y).mpr y
  have pp := (hp Y y).1
  have sp := (hp Y y).2
  obtain ⟨_,sP,comm⟩ := hP B Y b y
  have ql : p Y * q B Y = q B Y := by dsimp [q]; rw [mul_sub,← mul_assoc,pp]
  have qr : q B Y * p Y = q B Y := by dsimp [q]; rw [sub_mul,pp,mul_assoc,← comm,← mul_assoc,pp]
  have sq : star (q B Y) = q B Y := by dsimp [q]; rw [star_sub,sp,star_mul,sP,sp,← comm]
  have n1 : q B Y * p (T Y) ≠ 0 := by
    intro e
    have z := congrArg (fun r => r * (u:R) * q B Y) e
    change q B Y * p (T Y) * (u:R) * q B Y = 0 * (u:R) * q B Y at z
    rw [heq Y y,zero_mul,zero_mul,mul_assoc _ _ (u:R),mul_assoc _ _ (u:R),Units.inv_mul,mul_one,
      mul_assoc _ _ (q B Y),mul_assoc _ _ (q B Y),ql] at z
    exact nz (by simpa [mul_assoc] using z)
  let d : R := (u:R) * q B Y * ((u⁻¹:Rˣ):R)
  have hu' : star ((u⁻¹:Rˣ):R) = (u:R) := by rw [← hu,star_star]
  have sd : star d = d := by dsimp [d]; rw [star_mul,star_mul,hu',sq,hu,mul_assoc]
  have n2 : d * p Y ≠ 0 := by
    intro e
    have z := congrArg star e
    rw [star_zero,star_mul,sd,sp] at z
    apply nz
    have eq := congrArg (fun r => q B Y * r * (u:R)) z
    dsimp [d] at eq
    rw [mul_zero,zero_mul,← mul_assoc (q B Y) (p Y),qr,mul_assoc,mul_assoc _ _ (u:R),Units.inv_mul,mul_one] at eq
    simpa only [mul_assoc] using eq
  have td : d * p (T Y) = d := by
    rw [heq Y y]
    dsimp [d]
    rw [mul_assoc _ _ (_ * _),← mul_assoc ((u⁻¹:Rˣ):R),← mul_assoc ((u⁻¹:Rˣ):R),Units.inv_mul,one_mul,← mul_assoc,mul_assoc (u:R) (q B Y) (p Y),qr]
  have old := increase B Y (T Y) b y ty (q B Y) qr n1 (fun Z z => kill B Y Z b y z)
  have new : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → h (T B) (T Y) ≤ h (T B) (seg (T Y) Y t) := by
    apply increase (T B) (T Y) Y tb ty y d td n2
    intro Z z hz
    obtain ⟨W,rfl⟩ := T.surjective Z
    have w := (hV W).mp z
    rw [hi _ _ b w,hi _ _ b y] at hz
    have e := kill B Y W b y w hz
    rw [heq W w]
    dsimp [d]
    rw [mul_assoc _ _ (_ * _),← mul_assoc ((u⁻¹:Rˣ):R),← mul_assoc ((u⁻¹:Rˣ):R),Units.inv_mul,one_mul,← mul_assoc,mul_assoc (u:R) (q B Y) (p W),e,mul_zero,zero_mul]
  refine ⟨n1,n2,old,new,?_⟩
  have step (C A Z : X) (good : h C A ≤ h C (seg A Z (1/4))) :
      δ C A + 3/4 * δ A Z ≤ δ C Z + 4*E := by
    linarith only [(bound C A).1,(bound C (seg A Z (1/4))).2,good,
      con C A Z (1/4) (by norm_num) (by norm_num)]
  have s := step B Y (T Y) (old _ (by norm_num) (by norm_num))
  have r := step (T B) (T Y) Y (new _ (by norm_num) (by norm_num))
  linarith only [s,r,quad B Y (T Y) (T B),symm (T Y) (T B),symm (T B) Y,
    symm (T B) B,symm (T Y) Y,iso B Y]
