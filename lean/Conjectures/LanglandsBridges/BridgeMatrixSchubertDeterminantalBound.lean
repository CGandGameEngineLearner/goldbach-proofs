import Mathlib

namespace MS1257
noncomputable section
abbrev Mat (n : ℕ) (M : Type) := Matrix (Fin n) (Fin n) M
variable {n : ℕ} {M : Type} [CommRing M]

def pref (w : Fin n → ℤ) (r : ℕ) (h : r ≤ n) :=
  ∑ i : Fin r, w (Fin.castLE h i)

def dual (w : Fin n → ℤ) := fun i => -w (Fin.rev i)

def test (u : M) (y : Mat n (Localization.Away u)) (w : Fin n → ℤ) :=
  let j := algebraMap M (Localization.Away u)
  ∀ (r : ℕ) (h : r ≤ n) (b c : Fin r ↪ Fin n), ∃ a : M,
    j u ^ (-(pref w r h)).toNat * Matrix.det (y.submatrix b c) =
      j u ^ (pref w r h).toNat * j a

def bound (μ : Fin n → ℤ) (u : M) (x : (Mat n (Localization.Away u))ˣ) :=
  test u x.val μ ∧ test u (x⁻¹).val (dual μ)

def shape (u : M) (x : (Mat n (Localization.Away u))ˣ) (w : Fin n → ℤ) :=
  let j := algebraMap M (Localization.Away u)
  Monotone w ∧ ∃ a b : (Mat n M)ˣ,
    let y := a.val.map j * x.val * b.val.map j
    (∀ i l, i ≠ l → y i l = 0) ∧ ∀ i, j u ^ (-(w i)).toNat * y i i = j u ^ (w i).toNat
end
end MS1257

namespace MS1257
noncomputable section
variable {n : ℕ} {M : Type} [CommRing M]
  {u : M} {y : Mat n (Localization.Away u)} {w : Fin n → ℤ}

theorem test_right (ht : test u y w) (B : Mat n M) :
    test u (y * B.map (algebraMap M (Localization.Away u))) w := by
  classical
  let j := algebraMap M (Localization.Away u)
  intro r h b c
  have ex (g : Fin r → Fin n) : ∃ a : M,
      j u ^ (-(pref w r h)).toNat * Matrix.det (y.submatrix b g) =
        j u ^ (pref w r h).toNat * j a := by
    by_cases e : Function.Injective g
    · exact ht r h b ⟨g,e⟩
    obtain ⟨i,k,eq,ne⟩ := Function.not_injective_iff.mp e
    have z : (y.submatrix b g).det = 0 := Matrix.det_zero_of_column_eq ne
      (fun l => congrArg (y (b l)) eq)
    exact ⟨0,by rw [map_zero,z,mul_zero,mul_zero]⟩
  choose a ha using ex
  let P := B.map j
  have expand : ((y * P).submatrix b c).det =
      ∑ g : Fin r → Fin n, (y.submatrix b g).det * ∏ i, P (g i) (c i) := by
    simp only [Matrix.det_apply,Matrix.submatrix_apply,Matrix.mul_apply]
    simp_rw [Fintype.prod_sum,Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.prod_mul_distrib,smul_mul_assoc]
  refine ⟨∑ g : Fin r → Fin n, a g * ∏ i, B (g i) (c i),?_⟩
  change j u ^ _ * ((y * P).submatrix b c).det = j u ^ _ * j _
  rw [expand,map_sum,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [← mul_assoc,ha,map_mul,map_prod,mul_assoc]
  rfl

theorem test_t (ht : test u y w) : test u y.transpose w := by
  intro r h b c
  obtain ⟨a,ha⟩ := ht r h c b
  exact ⟨a,by
    change _ * (y.submatrix c b).transpose.det = _
    rw [Matrix.det_transpose]
    exact ha⟩

theorem test_left (ht : test u y w) (A : Mat n M) :
    test u (A.map (algebraMap M (Localization.Away u)) * y) w := by
  simpa [Matrix.transpose_mul,Matrix.transpose_map] using test_t (test_right (test_t ht) A.transpose)

def ju (u : M) : (Mat n M)ˣ →* (Mat n (Localization.Away u))ˣ :=
  Units.map ((algebraMap M (Localization.Away u)).mapMatrix (m := Fin n)).toMonoidHom

theorem forward {x : (Mat n (Localization.Away u))ˣ} (hb : bound w u x)
    (a b : (Mat n M)ˣ) : bound w u (ju u a * x * ju u b) := by
  refine ⟨test_right (test_left hb.1 a.val) b.val,?_⟩
  rw [mul_inv_rev,mul_inv_rev,← map_inv,← map_inv,← mul_assoc]
  exact test_right (test_left hb.2 (b⁻¹).val) (a⁻¹).val

theorem invariant (μ : Fin n → ℤ) (u : M) (x : (Mat n (Localization.Away u))ˣ)
    (a b : (Mat n M)ˣ) : bound μ u (ju u a * x * ju u b) ↔ bound μ u x := by
  refine ⟨fun h => ?_,fun h => forward h a b⟩
  simpa only [map_inv,← mul_assoc,inv_mul_cancel_left,one_mul,mul_inv_cancel_right,
    inv_mul_cancel] using forward h a⁻¹ b⁻¹

end
end MS1257

namespace MS1257
open Matrix Module
variable {n : ℕ} {M : Type} [CommRing M] [IsDomain M] [IsDiscreteValuationRing M]

theorem intDiag (u : M) (hu : Irreducible u) (Y : Mat n M) (hy : Y.det ≠ 0) :
    ∃ (a b : (Mat n M)ˣ) (d : Fin n → ℕ), Monotone d ∧
      a.val * Y * b.val = Matrix.diagonal (fun i => u ^ d i) := by
  let g := Matrix.toLin' Y
  have hi : Function.Injective g := Matrix.mulVec_injective_of_det_ne_zero hy
  let e := LinearEquiv.ofInjective g hi
  let b₀ := Pi.basisFun M (Fin n)
  have hr : Module.finrank M g.range = Module.finrank M (Fin n → M) := e.finrank_eq.symm
  let A := Submodule.smithNormalFormTopBasis b₀ hr
  let B := Submodule.smithNormalFormBotBasis b₀ hr
  let c := Submodule.smithNormalFormCoeffs b₀ hr
  have hc (i : Fin n) : c i ≠ 0 := Submodule.smithNormalFormCoeffs_ne_zero b₀ hr i
  choose d hd using fun i => IsDiscreteValuationRing.associated_pow_irreducible (hc i) hu
  choose r hr' using (show ∀ i, ∃ a : Mˣ, c i * a.val = u ^ d i from hd)
  let p := Tuple.sort d
  let a := A.reindex p.symm
  let b := ((B.map e.symm).unitsSMul r).reindex p.symm
  have leg (i : Fin n) : g (b i) = (u ^ d (p i)) • a i := by
    have zz : g (e.symm (B (p i))) = c (p i) • A (p i) :=
      (LinearEquiv.ofInjective_symm_apply g _).trans
        (Submodule.smithNormalFormBotBasis_def b₀ hr _)
    simp only [a,b,Basis.reindex_apply,Equiv.symm_symm,Basis.unitsSMul_apply,
      Basis.map_apply,Units.smul_def,map_smul,zz,← mul_smul,mul_comm _ (c (p i)),hr']
  let unit (v w : Basis (Fin n) M (Fin n → M)) : (Mat n M)ˣ :=
    ⟨v.toMatrix w,w.toMatrix v,v.toMatrix_mul_toMatrix_flip w,w.toMatrix_mul_toMatrix_flip v⟩
  refine ⟨unit a b₀,unit b₀ b,d ∘ p,Tuple.monotone_sort d,?_⟩
  have h := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b b₀ a b₀ g
  rw [show LinearMap.toMatrix b₀ b₀ g = Y from
    by rw [show b₀ = Pi.basisFun M (Fin n) from rfl,LinearMap.toMatrix_eq_toMatrix']; exact LinearMap.toMatrix'_toLin' _] at h
  refine h.trans ?_
  ext i j
  by_cases he : i = j
  · subst j
    simp [LinearMap.toMatrix_apply,leg]
  · simp [LinearMap.toMatrix_apply,leg,he]

omit [IsDiscreteValuationRing M] in
theorem intLift (u : M) (hu : Irreducible u) (x : (Mat n (Localization.Away u))ˣ) :
    ∃ (m : ℕ) (Y : Mat n M), Y.det ≠ 0 ∧
      Y.map (algebraMap M (Localization.Away u)) =
        ((algebraMap M (Localization.Away u)) u ^ m) • x.val := by
  let j := algebraMap M (Localization.Away u)
  have : IsDomain (Localization.Away u) := IsLocalization.Away.isDomain _ hu.ne_zero
  obtain ⟨⟨z,m,rfl⟩,hz⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers u) (fun t : Fin n × Fin n => x.val t.1 t.2)
  choose a ha using hz
  let Y : Mat n M := Matrix.of fun i l => a (i,l)
  have e : Y.map j = (j u ^ m) • x.val := by
    ext i l
    rw [← map_pow,Matrix.smul_apply,smul_eq_mul,← Algebra.smul_def]
    exact ha (i,l)
  refine ⟨m,Y,?_,e⟩
  have e' : j Y.det = (j u ^ m) ^ Fintype.card (Fin n) * x.val.det := by
    rw [RingHom.map_det]
    change (Y.map j).det = _
    rw [e,Matrix.det_smul]
  have un : IsUnit (j u) := IsLocalization.Away.algebraMap_isUnit u
  intro zy
  rw [zy,map_zero] at e'
  exact (mul_ne_zero (((un.pow m).pow _).ne_zero)
    (((Matrix.isUnit_iff_isUnit_det _).mp x.isUnit).ne_zero)) e'.symm

theorem standard (u : M) (hu : Irreducible u) (x : (Mat n (Localization.Away u))ˣ) :
    ∃ w, shape u x w := by
  let j := algebraMap M (Localization.Away u)
  obtain ⟨m,Y,hy,ey⟩ := intLift u hu x
  obtain ⟨a,b,d,hd,he⟩ := intDiag u hu Y hy
  let y := a.val.map j * x.val * b.val.map j
  have e : (j u ^ m) • y = (Matrix.diagonal fun i => u ^ d i).map j := by
    rw [← he, Matrix.map_mul, Matrix.map_mul,ey, Matrix.mul_smul,Matrix.smul_mul]
  have hh (i l : Fin n) : j u ^ m * y i l = j ((Matrix.diagonal fun i => u ^ d i) i l) :=
    congrArg (fun X => X i l) e
  have un : IsUnit (j u) := IsLocalization.Away.algebraMap_isUnit u
  refine ⟨fun i => (d i : ℤ) - m,?_,a,b,?_,?_⟩
  · intro i l h
    change (d i : ℤ) - m ≤ (d l : ℤ) - m
    have hle := hd h
    omega
  · intro i l h
    apply (un.pow m).mul_left_cancel
    rw [mul_zero]
    exact (hh i l).trans (by simp [h])
  · intro i
    have eq : j u ^ m * y i i = j u ^ d i := (hh i i).trans (by simp)
    change j u ^ (-((d i : ℤ) - m)).toNat * y i i = j u ^ ((d i : ℤ) - m).toNat
    apply (un.pow m).mul_left_cancel
    rw [mul_left_comm,eq,← pow_add,← pow_add]
    congr 1
    omega

end MS1257

namespace MS1257
noncomputable section
variable {M : Type} [CommRing M]

def powZ (u : M) (k : ℤ) : Localization.Away u :=
  ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away u) u).unit ^ k :
    (Localization.Away u)ˣ).val

theorem powZN (u : M) (k : ℕ) :
    powZ u k = algebraMap M (Localization.Away u) u ^ k := by
  simp [powZ]

theorem powZA (u : M) (k l : ℤ) : powZ u (k+l) = powZ u k * powZ u l := by
  simp only [powZ,zpow_add,Units.val_mul]

theorem powZU (u : M) (k : ℤ) : IsUnit (powZ u k) := Units.isUnit _

theorem powZ0 (u : M) : powZ u 0 = 1 := by simp [powZ]

theorem powZP {r : ℕ} (u : M) (w : Fin r → ℤ) :
    powZ u (∑ i, w i) = ∏ i, powZ u (w i) := by
  suffices ∀ s : Finset (Fin r), powZ u (∑ i ∈ s, w i) = ∏ i ∈ s, powZ u (w i) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [powZ0]
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,powZA,ih]

theorem criterion (u : M) (k : ℤ) (z a : Localization.Away u) :
    algebraMap M (Localization.Away u) u ^ (-k).toNat * z =
      algebraMap M (Localization.Away u) u ^ k.toNat * a ↔ z = powZ u k * a := by
  rw [← powZN,← powZN,show (k.toNat:ℤ) = ((-k).toNat:ℤ) + k by omega,powZA,mul_assoc]
  exact (powZU u _).mul_right_inj

theorem allowed [IsDomain M] (u : M) (hu : Irreducible u) (k d : ℤ) :
    (∃ a : M, powZ u d = powZ u k * algebraMap M (Localization.Away u) a) ↔ k ≤ d := by
  let j := algebraMap M (Localization.Away u)
  constructor
  · rintro ⟨a,h⟩
    by_contra! e
    have ez : (k-d).toNat ≠ 0 := by omega
    have huj : j 1 = j (u ^ (k-d).toNat * a) := by
      have p : powZ u d * j 1 = powZ u d * j (u ^ (k-d).toNat * a) := by
        rw [map_one,mul_one,map_mul,map_pow,← powZN,← mul_assoc,← powZA,
          show d + ((k-d).toNat:ℤ) = k by omega]
        exact h
      exact (powZU u _).mul_right_inj.mp p
    have eq : 1 = u ^ (k-d).toNat * a :=
      IsLocalization.injective (Localization.Away u)
        (powers_le_nonZeroDivisors_of_noZeroDivisors hu.ne_zero) huj
    exact hu.not_isUnit (isUnit_of_dvd_one (show u ∣ (1:M) by
      rw [eq]; exact dvd_mul_of_dvd_left (dvd_pow_self _ ez) _))
  intro e
  refine ⟨u ^ (d-k).toNat,?_⟩
  rw [map_pow,← powZN,← powZA,show k + ((d-k).toNat:ℤ) = d by omega]

end
end MS1257

namespace MS1257
variable {n r : ℕ} {w μ : Fin n → ℤ}

theorem least (hw : Monotone w) (h : r ≤ n) (f : Fin r ↪ Fin n) :
    pref w r h ≤ ∑ i, w (f i) := by
  let e := Tuple.sort f
  let d := f ∘ e
  have hd : StrictMono d := (Tuple.monotone_sort f).strictMono_of_injective
    (f.injective.comp e.injective)
  have lo (k : ℕ) (hk : k < r) : k ≤ (d ⟨k,hk⟩).val := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h0 : k < r := by omega
      have lt : (d ⟨k,h0⟩).val < (d ⟨k+1,hk⟩).val := hd (show (⟨k,h0⟩ : Fin r) < ⟨k+1,hk⟩ by
        exact Nat.lt_succ_self k)
      exact lt_of_le_of_lt (ih h0) lt
  calc
    pref w r h ≤ ∑ i, w (d i) := Finset.sum_le_sum fun i _ => hw (lo i i.isLt)
    _ = _ := Equiv.sum_comp e (fun i => w (f i))

theorem dualMono (hw : Monotone w) : Monotone (dual w) :=
  fun _ _ h => neg_le_neg (hw (Fin.rev_anti h))

theorem prefTop (w : Fin n → ℤ) : pref w n le_rfl = ∑ i, w i := rfl

theorem prefDual (w : Fin n → ℤ) (r : ℕ) (h : r ≤ n) :
    pref (dual w) r h = pref w (n-r) (Nat.sub_le _ _) - ∑ i, w i := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
  have eq : pref w (m+r-r) (Nat.sub_le _ _) = ∑ i : Fin m, w (Fin.castAdd r i) := by
    have d (k : ℕ) (h : k ≤ m+r) (e : k=m) : pref w k h = ∑ i : Fin m, w (Fin.castAdd r i) := by
      subst k
      rfl
    exact d _ _ (by omega)
  rw [eq,Fin.sum_univ_add]
  have tail : (∑ i : Fin r, w (Fin.rev (Fin.castLE h i))) =
      ∑ i : Fin r, w (Fin.natAdd m i) := by
    rw [← Equiv.sum_comp Fin.revPerm (fun i => w (Fin.natAdd m i))]
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg w
    apply Fin.ext
    simp [Fin.rev,Fin.revPerm]
    omega
  unfold pref dual
  rw [Finset.sum_neg_distrib,tail]
  ring

theorem prefExt (h : ∀ r (h : r ≤ n), pref μ r h = pref w r h) : μ = w := by
  funext i
  have h1 := h (i.val + 1) i.isLt
  have h0 := h i.val (Nat.le_of_lt i.isLt)
  unfold pref at h1 h0
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc] at h1
  exact add_left_cancel ((congrArg (fun z => z + μ i) h0.symm).trans h1)

theorem dominates :
    ((∀ r (h : r ≤ n), pref μ r h ≤ pref w r h) ∧
      (∀ r (h : r ≤ n), pref (dual μ) r h ≤ pref (dual w) r h)) ↔
    ((∑ i, w i) = ∑ i, μ i) ∧ ∀ r (h : r ≤ n), pref μ r h ≤ pref w r h := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨le_antisymm ?_ (a n le_rfl),a⟩
    have t := b n le_rfl
    rw [prefDual,prefDual] at t
    simpa [pref] using t
  rintro ⟨e,p⟩
  refine ⟨p,fun r h => ?_⟩
  rw [prefDual,prefDual,e]
  exact sub_le_sub (p _ _) le_rfl
end MS1257

namespace MS1257
noncomputable section
variable {n : ℕ} {M : Type} [CommRing M] [IsDomain M]
  {u : M} {y : Mat n (Localization.Away u)} {w : Fin n → ℤ}

omit [IsDomain M] in
theorem diag_minor (e : Equiv.Perm (Fin n))
    (zd : ∀ i l, i ≠ l → y i l = 0) (dg : ∀ i, y (e i) (e i) = powZ u (w i))
    {r : ℕ} (b c : Fin r ↪ Fin n) :
    ∃ a : M, (y.submatrix b c).det =
      powZ u (∑ i, w (e.symm (c i))) * algebraMap M (Localization.Away u) a := by
  classical
  let j := algebraMap M (Localization.Away u)
  let v := powZ u (∑ i, w (e.symm (c i)))
  have term (σ : Equiv.Perm (Fin r)) : ∃ a : M,
      ((Equiv.Perm.sign σ : ℤ) : Localization.Away u) * (∏ i, y (b (σ i)) (c i)) =
        v * j a := by
    by_cases h : ∀ i, b (σ i) = c i
    · refine ⟨((Equiv.Perm.sign σ : ℤ) : M),?_⟩
      rw [map_intCast,mul_comm]
      apply congrArg (· * _)
      unfold v
      rw [powZP]
      apply Finset.prod_congr rfl
      intro i _
      rw [h]
      simpa using dg (e.symm (c i))
    obtain ⟨i,ne⟩ := not_forall.mp h
    refine ⟨0,?_⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (zd _ _ ne),map_zero,mul_zero,mul_zero]
  choose a ha using term
  refine ⟨∑ σ, a σ,?_⟩
  rw [Matrix.det_apply',map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun σ _ => ha σ)

theorem diag_test (hu : Irreducible u) (hw : Monotone w) (e : Equiv.Perm (Fin n))
    (zd : ∀ i l, i ≠ l → y i l = 0) (dg : ∀ i, y (e i) (e i) = powZ u (w i))
    (μ : Fin n → ℤ) :
    test u y μ ↔ ∀ r (h : r ≤ n), pref μ r h ≤ pref w r h := by
  classical
  let j := algebraMap M (Localization.Away u)
  constructor
  · intro ht r h
    let c : Fin r ↪ Fin n := (Fin.castLEOrderEmb h).toEmbedding.trans e.toEmbedding
    have de : (y.submatrix c c).det = powZ u (pref w r h) := by
      have eq : y.submatrix c c = Matrix.diagonal (fun i => powZ u (w (Fin.castLE h i))) := by
        ext i l
        by_cases hil : i = l
        · subst l
          rw [Matrix.diagonal_apply_eq]
          exact dg _
        rw [Matrix.diagonal_apply_ne _ hil]
        exact zd _ _ (c.injective.ne hil)
      rw [eq,Matrix.det_diagonal,← powZP]
      rfl
    obtain ⟨a,ha⟩ := ht r h c c
    rw [de,criterion] at ha
    exact (allowed u hu _ _).mp ⟨a,ha⟩
  intro h r hr b c
  obtain ⟨a,ha⟩ := diag_minor e zd dg b c
  have le := (h r hr).trans (least hw hr (c.trans e.symm.toEmbedding))
  obtain ⟨d,hd⟩ := (allowed u hu _ _).mpr le
  refine ⟨d*a,?_⟩
  rw [criterion,ha,map_mul,← mul_assoc]
  exact congrArg (· * j a) hd
end
end MS1257

namespace MS1257

theorem diag_inv {n : ℕ} {M : Type} [CommRing M] {u : M}
    (y : (Mat n (Localization.Away u))ˣ) (w : Fin n → ℤ)
    (zd : ∀ i l, i ≠ l → y.val i l = 0)
    (dg : ∀ i, y.val i i = powZ u (w i)) :
    (∀ i l, i ≠ l → (y⁻¹).val i l = 0) ∧
    ∀ i, (y⁻¹).val (Fin.revPerm i) (Fin.revPerm i) = powZ u (dual w i) := by
  have E : y.val = Matrix.diagonal (fun i => powZ u (w i)) := by
    ext i l
    by_cases h : i = l
    · subst l; rw [Matrix.diagonal_apply_eq,dg]
    rw [Matrix.diagonal_apply_ne _ h, zd i l h]
  have W : (y⁻¹).val = Matrix.diagonal (fun i => powZ u (-w i)) := by
    apply y.isUnit.mul_left_cancel
    rw [Units.mul_inv,E,Matrix.diagonal_mul_diagonal]
    simp [← powZA,powZ0]
  rw [W]
  exact ⟨fun i l h => Matrix.diagonal_apply_ne _ h,fun i => Matrix.diagonal_apply_eq _ _⟩

end MS1257

namespace MS1257
variable {n : ℕ} {M : Type} [CommRing M] [IsDomain M]

theorem shape_iff (u : M) (hu : Irreducible u) (x : (Mat n (Localization.Away u))ˣ)
    (w : Fin n → ℤ) (hw : shape u x w) (μ : Fin n → ℤ) :
    bound μ u x ↔ ((∑ i, w i) = ∑ i, μ i) ∧
      ∀ (r : ℕ) (h : r ≤ n), pref μ r h ≤ pref w r h := by
  obtain ⟨mono,a,b,zd,dg⟩ := hw
  let y := ju u a * x * ju u b
  have eg (i) : y.val i i = powZ u (w i) := by
    have p := (criterion u (w i) (y.val i i) 1).mp (by rw [mul_one]; exact dg i)
    exact p.trans (mul_one _)
  obtain ⟨iz,ig⟩ := diag_inv y w zd eg
  rw [← invariant μ u x a b]
  exact (and_congr (diag_test hu mono (Equiv.refl _) zd eg μ)
    (diag_test hu (dualMono mono) Fin.revPerm iz ig (dual μ))).trans dominates

theorem classify (μ : Fin n → ℤ) (_hμ : Monotone μ)
    (u : M) (hu : Irreducible u) (x : (Mat n (Localization.Away u))ˣ)
    (h : ∃ w, shape u x w) :
    (∃! w, shape u x w) ∧ ∀ w, shape u x w →
      (bound μ u x ↔ ((∑ i, w i) = ∑ i, μ i) ∧
        ∀ (r : ℕ) (h : r ≤ n), pref μ r h ≤ pref w r h) := by
  refine ⟨?_,fun w hw => shape_iff u hu x w hw μ⟩
  obtain ⟨w,hw⟩ := h
  refine ⟨w,hw,fun v hv => ?_⟩
  have bw := (shape_iff u hu x w hw w).mpr ⟨rfl,fun _ _ => le_rfl⟩
  have bv := (shape_iff u hu x v hv v).mpr ⟨rfl,fun _ _ => le_rfl⟩
  exact prefExt fun r hr => le_antisymm
    (((shape_iff u hu x w hw v).mp bv).2 r hr)
    (((shape_iff u hu x v hv w).mp bw).2 r hr)
end MS1257

namespace U1257
open TensorProduct
variable {R A D : Type} [CommRing R] [CommRing A] [Algebra R A] [CommRing D] [Algebra R D]
  [Module.Projective R D]

theorem coords (R : Type) [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    [Module.Projective R M] (x : M) :
    ∃ I : Ideal R, I.FG ∧ ∀ (E : Type) [CommRing E] [Algebra R E],
      (x ⊗ₜ[R] (1 : E)) = 0 ↔ I ≤ RingHom.ker (algebraMap R E) := by
  classical
  obtain ⟨s,hs⟩ := (inferInstance : Module.Projective R M).out
  let z := s x
  let S := (z : M → R) '' (z.support : Set M)
  refine ⟨Ideal.span S,Submodule.fg_span (z.support.finite_toSet.image z),?_⟩
  intro E _ _
  rw [Ideal.span_le]
  constructor
  · intro h a ha
    obtain ⟨y,_,rfl⟩ := ha
    let f : M →ₗ[R] R := (Finsupp.lapply y).comp s
    have e := congrArg (fun w : M ⊗[R] E => TensorProduct.lid R E (f.rTensor E w)) h
    change TensorProduct.lid R E ((z y) ⊗ₜ[R] 1) = TensorProduct.lid R E (f.rTensor E 0) at e
    rw [lid_tmul,map_zero,map_zero,Algebra.smul_def,mul_one] at e
    exact RingHom.mem_ker.mpr e
  · intro h
    have eq : x = ∑ y ∈ z.support, z y • y := by
      exact (hs x).symm.trans (Finsupp.linearCombination_apply R z)
    rw [eq,sum_tmul]
    apply Finset.sum_eq_zero
    intro y hy
    have e := RingHom.mem_ker.mp (h (show z y ∈ S from ⟨y,hy,rfl⟩))
    rw [smul_tmul,Algebra.smul_def,e,zero_mul,tmul_zero]

theorem split (t : A) (ht : Function.Injective (fun x : A => t*x))
    (p : A →ₐ[R] D) (hp : Function.Surjective p)
    (hk : RingHom.ker p.toRingHom = Ideal.span ({t} : Set A)) :
    ∃ (q : A →ₗ[R] A) (l : D →ₗ[R] A),
      (∀ x, q (t*x) = x) ∧ (∀ x, t * q x = x - l (p x)) ∧ p t = 0 := by
  obtain ⟨l,hl⟩ := Module.projective_lifting_property p.toLinearMap (LinearMap.id : D →ₗ[R] D) hp
  have hpl (d : D) : p (l d) = d := DFunLike.congr_fun hl d
  have hz (x : A) : p x = 0 ↔ t ∣ x := by
    change x ∈ RingHom.ker p.toRingHom ↔ _
    rw [hk,Ideal.mem_span_singleton]
  have hpt := (hz t).mpr (dvd_refl t)
  have dv (x : A) : t ∣ x - l (p x) := (hz _).mp (by rw [map_sub,hpl,sub_self])
  choose q hq using dv
  let Q : A →ₗ[R] A :=
    { toFun := q
      map_add' := fun x y => by
        apply ht
        change t*q (x+y) = t*(q x + q y)
        rw [mul_add,← hq,← hq,← hq,map_add,map_add]
        abel
      map_smul' := fun r x => by
        apply ht
        change t*q (r • x) = t*(r • q x)
        rw [mul_smul_comm,← hq,← hq,map_smul,map_smul,smul_sub] }
  refine ⟨Q,l,?_,fun x => (hq x).symm,hpt⟩
  intro x
  apply ht
  change t*q (t*x) = t*x
  rw [← hq,map_mul,hpt,zero_mul,map_zero,sub_zero]
end U1257
namespace U1257
open TensorProduct
variable {R A D : Type} [CommRing R] [CommRing A] [Algebra R A] [CommRing D] [Algebra R D]

theorem left (t : A) (q : A →ₗ[R] A) (hq : ∀ x, q (t*x) = x)
    (E : Type) [CommRing E] [Algebra R E] (v : A ⊗[R] E) :
    q.rTensor E (algebraMap A (A ⊗[R] E) t * v) = v := by
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    change q.rTensor E ((t ⊗ₜ[R] 1) * (x ⊗ₜ[R] y)) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,LinearMap.rTensor_tmul,hq]
  | add x y hx hy => rw [mul_add,map_add,hx,hy]

theorem inj (t : A) (q : A →ₗ[R] A) (hq : ∀ x, q (t*x) = x)
    (E : Type) [CommRing E] [Algebra R E] :
    let M := A ⊗[R] E
    Function.Injective (algebraMap M (Localization.Away (algebraMap A M t))) := by
  intro M u v h
  let w := algebraMap A M t
  obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq w h
  clear h
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    apply ih
    rw [pow_succ',mul_assoc,mul_assoc] at hn
    exact (left t q hq E _).symm.trans ((congrArg (q.rTensor E) hn).trans (left t q hq E _))

theorem dvdOne (t : A) (q : A →ₗ[R] A) (p : A →ₐ[R] D) (l : D →ₗ[R] A)
    (hl : ∀ x, t * q x = x - l (p x)) (hpt : p t = 0)
    (E : Type) [CommRing E] [Algebra R E] (x : A) :
    let M := A ⊗[R] E
    let a := algebraMap A M
    a t ∣ a x ↔ p x ⊗ₜ[R] (1 : E) = 0 := by
  intro M a
  constructor
  · rintro ⟨v,hv⟩
    change p.toLinearMap.rTensor E (a x) = 0
    rw [hv]
    clear hv
    induction v using TensorProduct.inductionOn with
    | tmul y e =>
      change p.toLinearMap.rTensor E ((t ⊗ₜ[R] 1) * (y ⊗ₜ[R] e)) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul,LinearMap.rTensor_tmul]
      change p (t*y) ⊗ₜ[R] _ = _
      rw [map_mul,hpt,zero_mul,zero_tmul]
    | add x y hx hy => rw [mul_add,map_add,hx,hy,zero_add]
  · intro h
    have e : a (l (p x)) = 0 := by
      change l.rTensor E (p x ⊗ₜ[R] (1 : E)) = _
      rw [h,map_zero]
    exact ⟨a (q x),by rw [← map_mul,hl,map_sub,e,sub_zero]⟩

theorem powers [Module.Projective R D] (t : A) (q : A →ₗ[R] A) (p : A →ₐ[R] D) (l : D →ₗ[R] A)
    (hq : ∀ x, q (t*x) = x) (hl : ∀ x, t * q x = x - l (p x)) (hpt : p t = 0)
    (n : ℕ) (x : A) :
    ∃ I : Ideal R, I.FG ∧ ∀ (E : Type) [CommRing E] [Algebra R E],
      let a := algebraMap A (A ⊗[R] E)
      a t ^ n ∣ a x ↔ I ≤ RingHom.ker (algebraMap R E) := by
  induction n generalizing x with
  | zero =>
    refine ⟨⊥,Submodule.fg_bot,?_⟩
    intro E _ _
    simp
  | succ n ih =>
    obtain ⟨I,fi,hi⟩ := coords R (p x)
    obtain ⟨J,fj,hj⟩ := ih (q x)
    refine ⟨I ⊔ J,Submodule.FG.sup fi fj,?_⟩
    intro E _ _ a
    have ho : a t ∣ a x ↔ I ≤ RingHom.ker (algebraMap R E) :=
      (dvdOne t q p l hl hpt E x).trans (hi E)
    have hp : a t ^ n ∣ a (q x) ↔ J ≤ RingHom.ker (algebraMap R E) := hj E
    rw [sup_le_iff,← ho,← hp,pow_succ']
    constructor
    · rintro ⟨v,h⟩
      rw [mul_assoc] at h
      refine ⟨⟨_,h⟩,v,?_⟩
      change q.rTensor E (a x) = _
      rw [h]
      exact left t q hq E _
    · rintro ⟨⟨w,hw⟩,⟨v,hv⟩⟩
      have he : a (q x) = w := by
        change q.rTensor E (a x) = _
        rw [hw]
        exact left t q hq E _
      exact ⟨v,by rw [mul_assoc,← hv,he,hw]⟩
end U1257
namespace U1257
open TensorProduct
variable {R A D : Type} [CommRing R] [CommRing A] [Algebra R A] [CommRing D] [Algebra R D]
  [Module.Projective R D]

theorem single (t : A) (ht : Function.Injective (fun x : A => t*x))
    (p : A →ₐ[R] D) (hp : Function.Surjective p)
    (hk : RingHom.ker p.toRingHom = Ideal.span ({t} : Set A)) (z : Localization.Away t) :
    ∃ I : Ideal R, I.FG ∧ ∀ (E : Type) [CommRing E] [Algebra R E],
      let M := TensorProduct R A E
      let a := algebraMap A M
      let h := IsLocalization.Away.map (Localization.Away t) (Localization.Away (a t)) a t
      (∃ u : M, algebraMap M (Localization.Away (a t)) u = h z) ↔
        I ≤ RingHom.ker (algebraMap R E) := by
  obtain ⟨q,l,hq,hl,hpt⟩ := split t ht p hp hk
  obtain ⟨n,x,e⟩ := IsLocalization.Away.surj t z
  obtain ⟨I,fi,hi⟩ := powers t q p l hq hl hpt n x
  refine ⟨I,fi,?_⟩
  intro E _ _ M a h
  let j := algebraMap M (Localization.Away (a t))
  have m (u : A) : h (algebraMap A (Localization.Away t) u) = j (a u) :=
    IsLocalization.map_eq _ u
  have f : h z * j (a t) ^ n = j (a x) := by
    rw [← m,← m,← map_pow,← map_mul,e]
  apply Iff.trans _ (hi E)
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨v,inj t q hq E ?_⟩
    change j (a x) = j (a t ^ n * v)
    rw [← f,map_mul,map_pow,show j v = h z from hv,mul_comm]
  · rintro ⟨v,hv⟩
    refine ⟨v,?_⟩
    apply (IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away (a t)) (a t) n).mul_right_cancel
    change j v * j (a t) ^ n = h z * j (a t) ^ n
    rw [f,hv,map_mul,map_pow,mul_comm]
end U1257
namespace U1257
open TensorProduct
variable {R A D : Type} [CommRing R] [CommRing A] [Algebra R A] [CommRing D] [Algebra R D]
  [Module.Projective R D]

theorem several (t : A) (ht : Function.Injective (fun x : A => t*x))
    (p : A →ₐ[R] D) (hp : Function.Surjective p)
    (hk : RingHom.ker p.toRingHom = Ideal.span ({t} : Set A)) {ι : Type}
    (z : ι → Localization.Away t) (S : Finset ι) :
    ∃ I : Ideal R, I.FG ∧ ∀ (E : Type) [CommRing E] [Algebra R E],
      let M := TensorProduct R A E
      let a := algebraMap A M
      let h := IsLocalization.Away.map (Localization.Away t) (Localization.Away (a t)) a t
      (∀ i ∈ S, ∃ u : M, algebraMap M (Localization.Away (a t)) u = h (z i)) ↔
        I ≤ RingHom.ker (algebraMap R E) := by
  choose I fi hi using fun i => single t ht p hp hk (z i)
  refine ⟨S.sup I,Submodule.fg_finset_sup S I (fun i _ => fi i),?_⟩
  intro E _ _ M a h
  rw [Finset.sup_le_iff]
  exact forall_congr' fun i => forall_congr' fun _ => hi i E

theorem uniq {I J : Ideal R} (h : ∀ (E : Type) [CommRing E] [Algebra R E],
    I ≤ RingHom.ker (algebraMap R E) ↔ J ≤ RingHom.ker (algebraMap R E)) : I = J := by
  have m := h (R ⧸ I)
  have n := h (R ⧸ J)
  rw [Ideal.Quotient.algebraMap_eq,Ideal.mk_ker] at m n
  exact le_antisymm (n.mpr le_rfl) (m.mp le_rfl)
end U1257
namespace MS1257
noncomputable section
variable {R A D : Type} [CommRing R] [CommRing A] [Algebra R A] [CommRing D] [Algebra R D]
  [Module.Projective R D] {n : ℕ}

def normMinor (t : A) (w : ℤ) (d : Localization.Away t) :=
  let j := algebraMap A (Localization.Away t)
  let r : Localization.Away t := IsLocalization.Away.invSelf t
  r ^ w.toNat * (j t ^ (-w).toNat * d)

theorem normMinor_map {M : Type} [CommRing M] (t : A) (w : ℤ) (d : Localization.Away t)
    (a : A →+* M) :
    let j := algebraMap M (Localization.Away (a t))
    let h := IsLocalization.Away.map (Localization.Away t) (Localization.Away (a t)) a t
    (∃ u : M, j u = h (normMinor t w d)) ↔
      ∃ u : M, j (a t) ^ (-w).toNat * h d = j (a t) ^ w.toNat * j u := by
  intro j h
  let k := algebraMap A (Localization.Away t)
  have he : j (a t) ^ w.toNat * h (normMinor t w d) =
      j (a t) ^ (-w).toNat * h d := by
    have m : h (k t) = j (a t) := IsLocalization.map_eq _ t
    rw [← m,← map_pow h,← map_pow h,← map_mul,← map_mul]
    change h (k t ^ w.toNat * (IsLocalization.Away.invSelf t ^ w.toNat *
        (k t ^ (-w).toNat * d))) = _
    rw [← mul_assoc,← mul_pow,IsLocalization.Away.mul_invSelf,one_pow,one_mul]
  rw [← he]
  refine exists_congr fun u => ⟨fun hu => by rw [hu],fun hu => ?_⟩
  exact (IsLocalization.Away.algebraMap_pow_isUnit (S := Localization.Away (a t))
    (a t) w.toNat).mul_left_cancel hu.symm

abbrev Idx (n : ℕ) := Σ r : Fin (n+1), (Fin r.val ↪ Fin n) × (Fin r.val ↪ Fin n)
def zMinor (t : A) (w : Fin n → ℤ) (y : Mat n (Localization.Away t)) (i : Idx n) :=
  normMinor t (pref w i.1.val (Nat.le_of_lt_succ i.1.isLt))
    (Matrix.det (y.submatrix i.2.1 i.2.2))

theorem testIdeal (t : A) (ht : Function.Injective (fun x : A => t*x))
    (p : A →ₐ[R] D) (hp : Function.Surjective p)
    (hk : RingHom.ker p.toRingHom = Ideal.span ({t} : Set A))
    (w : Fin n → ℤ) (y : Mat n (Localization.Away t)) :
    ∃ I : Ideal R, I.FG ∧ ∀ (E : Type) [CommRing E] [Algebra R E],
      let M := TensorProduct R A E
      let a := algebraMap A M
      let h := IsLocalization.Away.map (Localization.Away t) (Localization.Away (a t)) a t
      test (a t) (h.mapMatrix y) w ↔ I ≤ RingHom.ker (algebraMap R E) := by
  classical
  obtain ⟨I,fi,hi⟩ := U1257.several t ht p hp hk (zMinor t w y) Finset.univ
  refine ⟨I,fi,?_⟩
  intro E _ _ M a h
  refine Iff.trans ?_ (hi E)
  constructor
  · intro hy i _
    refine (normMinor_map t (pref w i.1.val (Nat.le_of_lt_succ i.1.isLt))
      (Matrix.det (y.submatrix i.2.1 i.2.2)) a).mpr ?_
    rw [RingHom.map_det]
    exact hy i.1.val (Nat.le_of_lt_succ i.1.isLt) i.2.1 i.2.2
  · intro he r hr b c
    let i : Idx n := ⟨⟨r,Nat.lt_succ_of_le hr⟩,b,c⟩
    have d := (normMinor_map t (pref w r hr) (Matrix.det (y.submatrix b c)) a).mp
      (he i (Finset.mem_univ i))
    rw [RingHom.map_det] at d
    exact d

theorem first (t : A) (ht : Function.Injective (fun x : A => t*x))
    (p : A →ₐ[R] D) (hp : Function.Surjective p)
    (hk : RingHom.ker p.toRingHom = Ideal.span ({t} : Set A))
    (μ : Fin n → ℤ) (g : (Mat n (Localization.Away t))ˣ) :
    let base := fun (E : Type) [CommRing E] [Algebra R E] =>
      let M := TensorProduct R A E
      let a := algebraMap A M
      let h := IsLocalization.Away.map (Localization.Away t) (Localization.Away (a t)) a t
      Units.map (h.mapMatrix (m := Fin n)).toMonoidHom g
    ∃! I : Ideal R, I.FG ∧ ∀ (E : Type) [CommRing E] [Algebra R E],
      bound μ (algebraMap A (TensorProduct R A E) t) (base E) ↔
        I ≤ RingHom.ker (algebraMap R E) := by
  intro base
  obtain ⟨I,fi,hi⟩ := testIdeal t ht p hp hk μ g.val
  obtain ⟨J,fj,hj⟩ := testIdeal t ht p hp hk (dual μ) (g⁻¹).val
  have he (E : Type) [CommRing E] [Algebra R E] :
      bound μ (algebraMap A (TensorProduct R A E) t) (base E) ↔
        I ⊔ J ≤ RingHom.ker (algebraMap R E) := by
    rw [sup_le_iff]
    exact and_congr (hi E) (hj E)
  refine ⟨I ⊔ J,⟨Submodule.FG.sup fi fj,he⟩,?_⟩
  intro L hL
  apply U1257.uniq
  intro E _ _
  exact (hL.2 E).symm.trans (he E)
end
end MS1257


theorem Conjectures.LanglandsBridges.BridgeMatrixSchubertDeterminantalBound : (by
  classical
  exact
    ∀ (R A : Type) [CommRing R] [CommRing A] [Algebra R A] (t : A),
    Function.Injective (fun x : A => t * x) →
    ∀ (D : Type) [CommRing D] [Algebra R D] [Module.Finite R D] [Module.Projective R D]
      (p : A →ₐ[R] D), Function.Surjective p →
    RingHom.ker p.toRingHom = Ideal.span ({t} : Set A) →
    ∀ (n : ℕ) (μ : Fin n → ℤ), Monotone μ →
    let pref := fun (w : Fin n → ℤ) (r : ℕ) (h : r ≤ n) =>
      ∑ i : Fin r, w (Fin.castLE h i)
    let dual := fun w : Fin n → ℤ => fun i => -w (Fin.rev i)
    let Mat := fun L : Type => Matrix (Fin n) (Fin n) L
    let bound := fun (M : Type) [CommRing M] (u : M) (x : (Mat (Localization.Away u))ˣ) =>
      let j := algebraMap M (Localization.Away u)
      let test := fun (y : Mat (Localization.Away u)) (w : Fin n → ℤ) =>
        ∀ (r : ℕ) (h : r ≤ n) (b c : Fin r ↪ Fin n), ∃ a : M,
          j u ^ (-(pref w r h)).toNat * Matrix.det (y.submatrix b c) =
            j u ^ (pref w r h).toNat * j a
      test x.val μ ∧ test (x⁻¹).val (dual μ)
    ∀ (g : (Mat (Localization.Away t))ˣ),
    let base := fun (E : Type) [CommRing E] [Algebra R E] =>
      let M := TensorProduct R A E
      let a := algebraMap A M
      let h := IsLocalization.Away.map (Localization.Away t) (Localization.Away (a t)) a t
      Units.map (h.mapMatrix (m := Fin n)).toMonoidHom g
    (∃! I : Ideal R, I.FG ∧ ∀ (E : Type) [CommRing E] [Algebra R E],
      (bound (TensorProduct R A E) (algebraMap A (TensorProduct R A E) t) (base E) ↔
        I ≤ RingHom.ker (algebraMap R E))) ∧
    (∀ (M : Type) [CommRing M] (u : M) (x : (Mat (Localization.Away u))ˣ)
        (a b : (Mat M)ˣ),
      let j := Units.map ((algebraMap M (Localization.Away u)).mapMatrix (m := Fin n)).toMonoidHom
      bound M u (j a * x * j b) ↔ bound M u x) ∧
    ∀ (M : Type) [CommRing M] [IsDomain M] [IsDiscreteValuationRing M]
      (u : M), Irreducible u → ∀ x : (Mat (Localization.Away u))ˣ,
      let j := algebraMap M (Localization.Away u)
      let shape := fun w : Fin n → ℤ => Monotone w ∧
        ∃ a b : (Mat M)ˣ,
          let y := a.val.map j * x.val * b.val.map j
          (∀ i l, i ≠ l → y i l = 0) ∧ ∀ i, j u ^ (-(w i)).toNat * y i i = j u ^ (w i).toNat
      (∃! w, shape w) ∧
      ∀ w, shape w →
        (bound M u x ↔ ((∑ i, w i) = ∑ i, μ i) ∧
          ∀ (r : ℕ) (h : r ≤ n), pref μ r h ≤ pref w r h)) := by
  intro R A _ _ _ t ht D _ _ _ _ p hp hk n μ hμ pref dual Mat bound g base
  exact ⟨MS1257.first t ht p hp hk μ g,fun M _ u x a b => MS1257.invariant μ u x a b,
    fun M _ _ _ u hu x => MS1257.classify μ hμ u hu x (MS1257.standard u hu x)⟩
