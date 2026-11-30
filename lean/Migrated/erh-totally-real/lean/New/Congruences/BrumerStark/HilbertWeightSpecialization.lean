import New.Congruences.BrumerStark.HilbertGlobalCoefficients

/-! # Specializing the two-dimensional representation in Wiles's interpolation lemma

In Wiles, Invent. Math. 94 (1988), Lemma 2.2.3, the known representations may use
different bases. In a basis of eigenvectors for complex conjugation their diagonal
entries and their products of opposite off-diagonal entries are determined by traces.
These coordinates interpolate and give a matrix representation at a further weight.
-/

open Matrix New

namespace ERH.DKRibet

/-- Wiles's simultaneous matrix numerator in an actual sign basis, with common
denominator the product of the upper entry of `u` and the lower entry of `v`. -/
def wilesMatrix {K : Type*} [CommRing K] (u v m : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K :=
  let z := u 0 1 * v 1 0
  !![z * m 0 0, m 0 1 * v 1 0; z * u 0 1 * m 1 0, z * m 1 1]

private theorem wilesMatrix_mul {K : Type*} [CommRing K] (u v m n : Matrix (Fin 2) (Fin 2) K) :
    wilesMatrix u v m * wilesMatrix u v n = (u 0 1 * v 1 0) • wilesMatrix u v (m * n) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wilesMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem wilesMatrix_one {K : Type*} [CommRing K] (u v : Matrix (Fin 2) (Fin 2) K) :
    wilesMatrix u v 1 = (u 0 1 * v 1 0) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wilesMatrix]

/-- On the open chart, division by the cross product recovers all source matrices in
one basis. This also preserves the orientation of the ordinary local quotient. -/
theorem wilesMatrix_eq_smul_conjugate {K : Type*} [Field K]
    (u v : Matrix (Fin 2) (Fin 2) K) (hz : u 0 1 * v 1 0 ≠ 0) :
    ∃ P : GL (Fin 2) K, ∀ m, wilesMatrix u v m =
      (u 0 1 * v 1 0) • ((P⁻¹).val * m * P.val) := by
  have hu := left_ne_zero_of_mul hz
  let P : GL (Fin 2) K :=
    ⟨!![u 0 1, 0; 0, 1], !![(u 0 1)⁻¹, 0; 0, 1], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hu], by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hu]⟩
  refine ⟨P, fun m ↦ ?_⟩
  ext i j
  change wilesMatrix u v m i j = (u 0 1 * v 1 0) *
    ((!![(u 0 1)⁻¹, 0; 0, 1] * m * !![u 0 1, 0; 0, 1]) i j)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, wilesMatrix]
  fin_cases i <;> fin_cases j <;> simp [hu, field, mul_comm, mul_left_comm, mul_assoc]

/-- Wiles's numerator as a matrix over the family ring, expressed in the two diagonal
coordinate functions and the cross products. -/
def wilesFamilyNumerator {G R : Type*} [CommRing R] (a d : G → R) (x : G → G → R)
    (u v g : G) : Matrix (Fin 2) (Fin 2) R :=
  let z := x u v
  !![z * a g, x g v; z * x u g, z * d g]

/-- The common matrix over the weight ring on a Wiles chart. Its denominator is
nonzero at the new weight. A source weight either has a nonzero change of basis
with the stated scalar or gives a numerator with identically zero bottom row. -/
def HasWilesWeightChart {G R K ι : Type} [Group G] [CommRing R] [Field K]
    (point : ι → R →+* K) (r : ι → G →* GL (Fin 2) K) (w : R →+* K)
    (ρ : G →* GL (Fin 2) K) : Prop :=
  ∃ (z : R) (N : G → Matrix (Fin 2) (Fin 2) R), w z ≠ 0 ∧
    (∀ i, (point i z = 0 ∧ ∀ g j, point i (N g 1 j) = 0) ∨
      ∃ P : GL (Fin 2) K, ∀ g, (N g).map (point i) = point i z • (P⁻¹ * r i g * P).val) ∧
    ∀ g, (ρ g).val = (w z)⁻¹ • (N g).map w

/-- Changing the bases used at the source weights preserves the common chart. -/
theorem HasWilesWeightChart.conjugate_sources {G R K ι : Type} [Group G] [CommRing R] [Field K]
    {point : ι → R →+* K} {r r' : ι → G →* GL (Fin 2) K} {w : R →+* K}
    {ρ : G →* GL (Fin 2) K} (chart : HasWilesWeightChart point r' w ρ)
    (P : ι → GL (Fin 2) K) (hP : ∀ i g, r' i g = (P i)⁻¹ * r i g * P i) :
    HasWilesWeightChart point r w ρ := by
  obtain ⟨z,N,hz,source,target⟩ := chart
  refine ⟨z,N,hz,fun i ↦ ?_,target⟩
  rcases source i with vanish | ⟨Q,hQ⟩
  · exact Or.inl vanish
  · exact Or.inr ⟨P i * Q, fun g ↦ (hQ g).trans (by rw [hP]; simp [mul_assoc])⟩

/-- If the original weights separate the coefficient ring and carry the prescribed traces,
then any new specialization with continuous trace has a continuous representation with that
trace. The source representations are written in eigenbases for the same complex conjugation.
The coefficient ring can be taken after inverting two, including at dyadic weights. -/
theorem exists_rep_at_weight_of_separating_traces
    {G R ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommRing R]
    {p : ℕ} [Fact p.Prime] (half : R) (hhalf : half + half = 1)
    (point : ι → R →+* PadicAlgCl p)
    (hsep : Function.Injective fun r : R ↦ fun i ↦ point i r)
    (r : ι → G →* GL (Fin 2) (PadicAlgCl p)) (c : G)
    (hc : ∀ i, (r i c).val = !![1, 0; 0, -1]) (T : G → R)
    (hT : ∀ i g, point i (T g) = (r i g).val.trace)
    (w : R →+* PadicAlgCl p) (hw : Continuous fun g ↦ w (T g)) :
    ∃ ρ : G →* GL (Fin 2) (PadicAlgCl p), Continuous ρ ∧ (∀ g, (ρ g).val.trace = w (T g)) ∧
      (∀ g h, (∀ s t, w (T (s * g * t)) = w (T (s * h * t))) → ρ g = ρ h) ∧
      ((∀ g, (ρ g).val 1 0 = 0) ∨ HasWilesWeightChart point r w ρ) := by
  classical
  let a (g : G) := half * (T g + T (g * c))
  let d (g : G) := T g - a g
  let x (g h : G) := a (g * h) - a g * a h
  have ha i g : point i (a g) = (r i g).val 0 0 := by
    have hh : point i half + point i half = 1 := by simpa using congrArg (point i) hhalf
    calc
      _ = (point i half + point i half) * (r i g).val 0 0 := by
        simp [a, hT, map_mul, hc, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      _ = _ := by rw [hh, one_mul]
  have hd i g : point i (d g) = (r i g).val 1 1 := by
    simp [d, hT, ha, Matrix.trace_fin_two]
  have hx i g h : point i (x g h) = (r i g).val 0 1 * (r i h).val 1 0 := by
    simp [x, ha, map_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have sep {M N : Matrix (Fin 2) (Fin 2) R}
      (h : ∀ i, M.map (point i) = N.map (point i)) : M = N := by
    ext j k
    apply hsep
    exact funext fun i ↦ congrFun (congrFun (h i) j) k
  have ca : Continuous fun g ↦ w (a g) := by
    simpa [a] using (hw.add (hw.comp (continuous_mul_const c))).const_mul (w half)
  have cd : Continuous fun g ↦ w (d g) := by simp only [d, map_sub]; exact hw.sub ca
  have cx : Continuous fun gh : G × G ↦ w (x gh.1 gh.2) := by
    simp only [x, map_sub, map_mul]
    exact (ca.comp continuous_mul).sub ((ca.comp continuous_fst).mul
      (ca.comp continuous_snd))
  have same g h (H : ∀ s t, w (T (s*g*t)) = w (T (s*h*t))) :
      w (a g) = w (a h) ∧ w (d g) = w (d h) ∧
      (∀ t, w (x g t) = w (x h t)) ∧ ∀ s, w (x s g) = w (x s h) := by
    have A s t : w (a (s*g*t)) = w (a (s*h*t)) := by
      simp only [a, map_mul, map_add, H s t]
      rw [show s*g*t*c = s*g*(t*c) by rw [mul_assoc (s*g)], H s (t*c), mul_assoc (s*h)]
    have Ag : w (a g) = w (a h) := by simpa using A 1 1
    have Tg : w (T g) = w (T h) := by simpa using H 1 1
    refine ⟨Ag, by simp [d, Ag, Tg], fun t ↦ ?_, fun s ↦ ?_⟩
    · simp [x, Ag, show w (a (g*t)) = w (a (h*t)) by simpa using A 1 t]
    · simp [x, Ag, show w (a (s*g)) = w (a (s*h)) by simpa using A s 1]
  by_cases hzero : ∀ u v, w (x u v) = 0
  · have ha_mul g h : a (g*h) = a g * a h + x g h := by simp [x]
    have hd_mul g h : d (g*h) = d g * d h + x h g := by
      apply hsep
      funext i
      simp [hd, hx, Matrix.mul_apply, Fin.sum_univ_two, mul_comm, add_comm]
    have ha_one : a 1 = 1 := hsep (funext fun i ↦ by simp [ha])
    have hd_one : d 1 = 1 := hsep (funext fun i ↦ by simp [hd])
    let M : G →* Matrix (Fin 2) (Fin 2) (PadicAlgCl p) :=
      { toFun := fun g ↦ !![w (a g), 0; 0, w (d g)]
        map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp [ha_one, hd_one]
        map_mul' := fun g h ↦ by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [ha_mul, hd_mul, hzero, Matrix.mul_apply, Fin.sum_univ_two] }
    refine ⟨M.toHomUnits, .of_coeHom_comp (continuous_matrix fun i j ↦ ?_), fun g ↦ ?_, fun g h H ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> first | exact ca | exact cd | exact continuous_const
    · rw [Matrix.trace_fin_two]
      change w (a g) + w (d g) = _
      simp [d]
    · obtain ⟨A, D, _, _⟩ := same g h H
      apply Units.ext
      change !![w (a g), 0; 0, w (d g)] = !![w (a h), 0; 0, w (d h)]
      rw [A, D]
    · exact Or.inl fun _ ↦ rfl
  · obtain ⟨u, v, hz⟩ := not_forall.mp hzero |>.imp fun u hu ↦ not_forall.mp hu
    let z := x u v
    let N := wilesFamilyNumerator a d x u v
    have hN i g : (N g).map (point i) = wilesMatrix (r i u).val (r i v).val (r i g).val := by
      ext j k
      fin_cases j <;> fin_cases k <;> simp [N, wilesFamilyNumerator, wilesMatrix, hx, ha, hd, mul_assoc]
    have N_one : N 1 = z • (1 : Matrix (Fin 2) (Fin 2) R) := by
      apply sep
      intro i
      rw [hN, map_one, Units.val_one, wilesMatrix_one]
      ext j k
      by_cases e : j = k <;> simp [e, z, hx]
    have N_mul g h : N g * N h = z • N (g*h) := by
      apply sep
      intro i
      rw [← RingHom.mapMatrix_apply, map_mul]
      change (N g).map (point i) * (N h).map (point i) = _
      rw [hN, hN, wilesMatrix_mul, ← Units.val_mul, ← map_mul, ← hN]
      ext j k
      simp [z, hx]
    let M : G →* Matrix (Fin 2) (Fin 2) (PadicAlgCl p) :=
      { toFun := fun g ↦ (w z)⁻¹ • (N g).map w
        map_one' := by
          rw [N_one]
          ext i j
          by_cases e : i = j <;> simp [Matrix.one_apply, e, hz, z]
        map_mul' := fun g h ↦ by
          change (w z)⁻¹ • w.mapMatrix (N (g*h)) =
            ((w z)⁻¹ • w.mapMatrix (N g)) * ((w z)⁻¹ • w.mapMatrix (N h))
          rw [smul_mul_assoc, mul_smul_comm, ← map_mul, N_mul]
          ext i j
          simp [hz, z] }
    refine ⟨M.toHomUnits, .of_coeHom_comp (continuous_matrix fun i j ↦ ?_), fun g ↦ ?_, fun g h H ↦ ?_, ?_⟩
    · change Continuous fun g ↦ (w z)⁻¹ * w (N g i j)
      apply Continuous.const_mul
      fin_cases i <;> fin_cases j
      · simpa [N, wilesFamilyNumerator, z] using ca.const_mul (w z)
      · exact cx.comp (continuous_id.prodMk continuous_const : Continuous fun g : G ↦ (g, v))
      · simpa [N, wilesFamilyNumerator, z] using (cx.comp (continuous_const.prodMk continuous_id :
          Continuous fun g : G ↦ (u, g))).const_mul (w z)
      · simpa [N, wilesFamilyNumerator, z] using cd.const_mul (w z)
    · rw [Matrix.trace_fin_two]
      change (w z)⁻¹ * w (z * a g) + (w z)⁻¹ * w (z * d g) = _
      simp [z, hz, d]
    · obtain ⟨A, D, X, X'⟩ := same g h H
      apply Units.ext
      change (w z)⁻¹ • (N g).map w = (w z)⁻¹ • (N h).map w
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [N, wilesFamilyNumerator, A, D, X, X']
    · right
      refine ⟨z,N,hz,fun i ↦ ?_,fun _ ↦ rfl⟩
      by_cases hi : point i z = 0
      · left
        refine ⟨hi, fun g j ↦ ?_⟩
        fin_cases j <;> simp [N, wilesFamilyNumerator, show point i (x u v) = 0 from hi]
      · right
        have cross : (r i u).val 0 1 * (r i v).val 1 0 ≠ 0 := by simpa [z, hx] using hi
        obtain ⟨P,H⟩ := wilesMatrix_eq_smul_conjugate _ _ cross
        refine ⟨P, fun g ↦ (hN i g).trans ((H (r i g).val).trans ?_)⟩
        rw [show point i z = _ from hx i u v, Units.val_mul, Units.val_mul]

end ERH.DKRibet
