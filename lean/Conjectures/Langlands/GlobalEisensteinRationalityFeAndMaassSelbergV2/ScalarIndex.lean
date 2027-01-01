import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Covariant
import Mathlib.Data.Fintype.Pigeonhole

/- Inlined from the local atk_lang_v2_p1W/InfiniteDigits.lean. -/
namespace ScaleMeasure
open AdelicHN GlobalSeries IsDedekindDomain HeightOneSpectrum WithZero
open scoped Classical
noncomputable section

structure Digits {A : Type} [CommRing A] (O : Subring A) (u : Aˣ) (n : ℕ) where
  rep : Fin n → A
  whole : ∀ b, rep b ∈ O
  spans : ∀ x ∈ O, ∃ b, u.inv * (rep b - x) ∈ O
  unique : ∀ b b', u.inv * (rep b - rep b') ∈ O → b = b'

variable {R S F : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
  {u : (Adele R S F)ˣ}

lemma small_iff (hu : uniformScale u) (x : Adele R S F) (hx : x ∈ integers R S F) :
    u.inv*x ∈ integers R S F ↔ ∀ p, Valued.v (placeInf p x) ≤ exp (-1) := by
  have aux {K : Type} [Field K] (v : Valuation K ℤᵐ⁰) (φ : Adele R S F →+* K) :
      v (φ (u.inv*x)) ≤ 1 ↔ v (φ x) ≤ v (φ u.val) := by
    have h : 0 < v (φ u.val) := lt_of_le_of_ne zero_le
      (v.ne_zero_iff.mpr (Units.map φ.toMonoidHom u).ne_zero).symm
    rw [← mul_le_mul_iff_right₀ h,← map_mul,← map_mul,← mul_assoc,u.val_inv,one_mul,mul_one]
  rw [mem_integers]
  simp only [aux,hu.1,hu.2,map_one]
  exact and_iff_right ((mem_integers _).mp hx).1

def infLift (R : Type) [CommRing R] [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]
    (x : S) : Adele R S F := (0,fun p => algebraMap F (p.adicCompletion F) (algebraMap S F x))

lemma lift_whole (x : S) : infLift (F := F) R x ∈ integers R S F := by
  constructor
  · intro p
    exact Subring.zero_mem _
  · intro p
    exact p.coe_algebraMap_mem S F x

variable [Finite (HeightOneSpectrum S)]

lemma approx_inf {a : S} (ha : a ≠ 0) (he : ∀ p : HeightOneSpectrum S, p.valuation F (algebraMap S F a) = exp (-1))
    (x : Adele R S F) (hx : x ∈ integers R S F) :
    ∃ b : S, ∀ p, Valued.v (placeInf p (infLift R b - x)) ≤ exp (-1) := by
  let w := algebraMap S F a
  have hw : w ≠ 0 := (map_ne_zero_iff (algebraMap S F) (IsFractionRing.injective S F)).mpr ha
  let z : FiniteAdeleRing S F := ⟨fun p => placeInf p x / algebraMap F (p.adicCompletion F) w,
    Filter.eventually_cofinite.mpr (Set.toFinite _)⟩
  obtain ⟨t,ht⟩ := finiteApproximation S F z
  have hd (p : HeightOneSpectrum S) :
      Valued.v (algebraMap F (p.adicCompletion F) (w*t) - placeInf p x) ≤ exp (-1) := by
    let f := algebraMap F (p.adicCompletion F)
    have h : Valued.v (f w) = exp (-1) := (val_diag p w).trans (he p)
    have e : f w * z p = placeInf p x := mul_div_cancel₀ _ ((map_ne_zero_iff f f.injective).mpr hw)
    rw [Valuation.map_sub_swap,map_mul,← show f w * (z p - f t) =
      placeInf p x - f w * f t by rw [mul_sub,e],map_mul,h]
    exact mul_le_of_le_one_right zero_le (ht p)
  have hi (p : HeightOneSpectrum S) : p.valuation F (w*t) ≤ 1 := by
    rw [← val_diag]
    have h := Valued.v.map_add_le ((hd p).trans (by rw [exp_le_one_iff]; decide)) (((mem_integers _).mp hx).2 p)
    rwa [sub_add_cancel] at h
  obtain ⟨b,hb⟩ := mem_integers_of_valuation_le_one F _ hi
  refine ⟨b,fun p => ?_⟩
  rw [← hb] at hd
  rw [map_sub]
  exact hd p

omit [Finite (HeightOneSpectrum S)] in
lemma lift_test (hu : uniformScale u) {a : S} (ha : a ≠ 0)
    (he : ∀ p : HeightOneSpectrum S, p.valuation F (algebraMap S F a) = exp (-1)) (b c : S) :
    u.inv * (infLift R b - infLift R c) ∈ integers R S F ↔
      Ideal.Quotient.mk (Ideal.span {a}) b = Ideal.Quotient.mk (Ideal.span {a}) c := by
  let f := algebraMap S F
  have hw : f a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective S F)).mpr ha
  rw [small_iff hu _ (Subring.sub_mem _ (lift_whole _) (lift_whole _)),Ideal.Quotient.eq,Ideal.mem_span_singleton]
  have eq (p : HeightOneSpectrum S) :
      Valued.v (placeInf p (infLift (F := F) R b - infLift R c)) = p.valuation F (f (b-c)) := by
    rw [map_sub (placeInf p),← val_diag,map_sub f,map_sub (algebraMap F _)]
    rfl
  simp only [eq]
  constructor
  · intro h
    have hi (p : HeightOneSpectrum S) : p.valuation F (f (b-c) / f a) ≤ 1 := by
      rw [map_div₀,he,div_le_iff₀ (lt_of_le_of_ne zero_le exp_ne_zero.symm),one_mul]
      exact h p
    obtain ⟨d,hd⟩ := mem_integers_of_valuation_le_one F _ hi
    refine ⟨d,IsFractionRing.injective S F ?_⟩
    change f (b-c) = f (a*d)
    rw [map_mul,show f d = _ from hd,mul_div_cancel₀ _ hw]
  · rintro ⟨d,hd⟩ p
    rw [hd,map_mul,map_mul,he]
    exact mul_le_of_le_one_right zero_le (p.valuation_le_one _)

theorem uniform_digits [Infinite S] {q : ℕ} (hq : 1 < q)
    (hpow : ∀ I : Ideal S, I ≠ ⊥ → ∃ n : ℕ, I.absNorm = q ^ n)
    (hd : 0 < delta (weight (S := S) q)) (hu : uniformScale u) :
    Nonempty (Digits (integers R S F) u (q ^ (delta (weight (S := S) q)).toNat)) := by
  let w := weight (S := S) q
  obtain ⟨a,ha,he⟩ := uniformizer S F hd
  let I := Ideal.span ({a} : Set S)
  have hcard : Nat.card (S ⧸ I) = q ^ (delta w).toNat := by
    rw [← Ideal.absNorm_eq_natCard]
    obtain ⟨d,hd'⟩ := hpow I (by simpa [I] using ha)
    have h := intTotal F hq hpow ha
    have hw : total w (algebraMap S F a) = -delta w := by
      simp only [total,princ,val_diag,he,log_exp,mul_neg_one,tsum_neg,delta]
    change total w (algebraMap S F a) = -↑(Nat.log q (Ideal.absNorm I)) at h
    rw [hw,hd',Nat.log_pow hq] at h
    rw [hd',neg_inj.mp h,Int.toNat_natCast]
  have : Finite (S ⧸ I) := finite_of_powers (R := S) hq hpow _ ha
  let _ := Fintype.ofFinite (S ⧸ I)
  let e := Fintype.equivFinOfCardEq (show Fintype.card (S ⧸ I) = _ by rw [← Nat.card_eq_fintype_card,hcard])
  choose b hb using fun i => Ideal.Quotient.mk_surjective (e.symm i)
  refine ⟨fun i => infLift R (b i),fun _ => lift_whole _,?_,?_⟩
  · intro x hx
    obtain ⟨c,hc⟩ := approx_inf ha he x hx
    let i := e (Ideal.Quotient.mk I c)
    have e' : Ideal.Quotient.mk I (b i) = Ideal.Quotient.mk I c := (hb i).trans (e.symm_apply_apply _)
    have h := (lift_test hu ha he _ _).mpr e'
    have h' := (small_iff hu _ (Subring.sub_mem _ (lift_whole _) hx)).mpr hc
    refine ⟨i,?_⟩
    have := Subring.add_mem _ h h'
    rwa [← mul_add,sub_add_sub_cancel] at this
  · intro i j hij
    exact e.symm.injective ((hb i).symm.trans (((lift_test hu ha he _ _).mp hij).trans (hb j)))

end
end ScaleMeasure

/- Inlined from the local atk_lang_v2_p1W/MatrixLattice.lean. -/
namespace ScaleMeasure
open AdelicHN GlobalSeries ConstantTerm
open scoped Matrix Classical
noncomputable section

variable {A : Type} [CommRing A] {m : ℕ}

def root (X : Mat m A) : Mid A m :=
  ⟨⟨block 1 X 0 1,block 1 (-X) 0 1,
    by rw [block_mul]; simp [block_one],
    by rw [block_mul]; simp [block_one]⟩,radical_mem (X := X) rfl⟩

lemma root_sub (X Y : Mat m A) : (root X)⁻¹ * root Y = root (Y-X) := by
  apply Subtype.ext
  apply Units.ext
  change block 1 (-X) 0 1 * block 1 Y 0 1 = block 1 (Y-X) 0 1
  rw [block_mul]
  simp [sub_eq_add_neg]

lemma root_surj (x : Mid A m) : ∃ X, x = root X := by
  obtain ⟨X,hX⟩ := unipotent x.property
  exact ⟨X,Subtype.ext (Units.ext hX)⟩

lemma block_clean (O : Subring A) {X : Mat m A} (h : clean O X) :
    clean O (block 1 X 0 1) := by
  intro i j
  rcases cases_fin i with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases cases_fin j with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [bll]; exact clean_one O _ _
  · rw [blh]; exact h _ _
  · rw [bhl]; exact O.zero_mem
  · rw [bhh]; exact clean_one O _ _

def shift (m : ℕ) (z : Aˣ) : Big m A := pair (central m z) 1
lemma shift_mem (m : ℕ) (z : Aˣ) : shift m z ∈ Para m A := levi_le (pair_mem _ _)
lemma shift_one (m : ℕ) : shift m (1 : Aˣ) = 1 := by
  rw [shift,show central m (1 : Aˣ) = 1 from Units.ext Matrix.diagonal_one,pair_one]

lemma shift_mul (m : ℕ) (z y : Aˣ) : shift m (z*y) = shift m z * shift m y := by
  rw [shift,shift,shift,pair_mul,one_mul]
  exact congrArg (fun x => pair x 1) (torus_mul (fun _ => z) (fun _ => y)).symm

lemma central_comm {n : ℕ} (z : Aˣ) (a : GlobalSeries.H n A) :
    central n z * a = a * central n z := by
  apply Units.ext
  change Matrix.diagonal (fun _ => z.val) * a.val = a.val * Matrix.diagonal (fun _ => z.val)
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm]

lemma shift_comm (z : Aˣ) (a b : GlobalSeries.H m A) :
    shift m z * pair a b = pair a b * shift m z := by
  rw [shift,pair_mul,pair_mul,one_mul,mul_one,central_comm]

lemma conjugate (X : Mat m A) (z : Aˣ) :
    (shift m z)⁻¹ * (root X).val * shift m z = (root (z.inv • X)).val := by
  apply Units.ext
  change block (central m z).inv 0 0 1 * block 1 X 0 1 *
      block (central m z).val 0 0 1 = block 1 (z.inv • X) 0 1
  rw [block_mul,block_mul]
  have eq : (central m z).inv * X = z.inv • X := by
    change Matrix.diagonal (fun _ => z.inv) * X = _
    ext i j
    rw [Matrix.diagonal_mul]
    rfl
  simp only [zero_mul,mul_zero,zero_add,add_zero,mul_one,one_mul,eq,Units.inv_val]

abbrev localL (O : Subring A) (m : ℕ) (z : Aˣ) :=
  lattice (compactGroup O (m+m)) (Mid A m) (shift m z)

lemma root_mem (O : Subring A) (X : Mat m A) (z : Aˣ) :
    root X ∈ localL O m z ↔ clean O (z.inv • X) := by
  rw [localL,lattice_mem,conjugate,mem_compact]
  constructor
  · intro h i j
    rw [← blh (1 : Mat m A) (z.inv • X) 0 1 i j]
    exact h.1 _ _
  · intro h
    refine ⟨block_clean O h,block_clean O ?_⟩
    intro i j
    rw [Matrix.neg_apply]
    exact O.neg_mem (h _ _)

lemma root_unit (O : Subring A) (X : Mat m A) : root X ∈ localL O m 1 ↔ clean O X := by
  rw [root_mem,show (1 : Aˣ).inv = 1 from rfl,one_smul]

lemma local_le {O : Subring A} {z : Aˣ} (hz : z.val ∈ O) : localL O m z ≤ localL O m 1 := by
  intro a ha
  obtain ⟨X,rfl⟩ := root_surj a
  rw [root_mem] at ha
  rw [root_unit]
  intro i j
  have e := O.mul_mem hz (ha i j)
  change z.val * (z.inv * X i j) ∈ O at e
  rwa [← mul_assoc,z.val_inv,one_mul] at e

end
end ScaleMeasure

/- Inlined from the local atk_lang_v2_p1W/LatticeIndex.lean. -/
namespace ScaleMeasure
open GlobalSeries AdelicHN ConstantTerm StripMeasure
open scoped Classical
noncomputable section
variable {A : Type} [CommRing A] {O : Subring A} {z : Aˣ} {n m : ℕ}

def idx (O : Subring A) (m : ℕ) (z : Aˣ) := (localL O m z).relIndex (localL O m 1)

theorem digits_index (D : Digits O z n) : idx O m z = n ^ (m*m) := by
  let V := localL O m 1
  let L := (localL O m z).subgroupOf V
  let T := Fin m → Fin m → Fin n
  let X : T → Mat m A := fun c => Matrix.of fun i j => D.rep (c i j)
  let p : T → V := fun c => ⟨root (X c),(root_unit _ _).mpr (fun i j => D.whole _)⟩
  let f : T → V ⧸ L := fun c => QuotientGroup.mk (p c)
  have eq (c : T) (b : V) (Y : Mat m A) (hy : b.val = root Y) :
      f c = QuotientGroup.mk b ↔ clean O (z.inv • (Y - X c)) := by
    rw [show f c = QuotientGroup.mk (p c) from rfl,QuotientGroup.eq]
    change (root (X c))⁻¹ * b.val ∈ localL O m z ↔ _
    rw [hy,root_sub,root_mem]
  have bij : Function.Bijective f := by
    constructor
    · intro c d h
      have he := (eq c (p d) (X d) rfl).mp h
      funext i j
      exact (D.unique _ _ (he i j)).symm
    · intro t
      obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective t
      obtain ⟨Y,hY⟩ := root_surj b.val
      have hw := b.property
      rw [hY] at hw
      have hy : clean O Y := (root_unit _ _).mp hw
      choose c hc using fun i j => D.spans (Y i j) (hy i j)
      refine ⟨c,(eq c b Y hY).mpr (fun i j => ?_)⟩
      change z.inv * (Y i j - D.rep (c i j)) ∈ O
      have h := O.neg_mem (hc i j)
      rwa [← mul_neg,neg_sub] at h
  change Nat.card (V ⧸ L) = _
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_eq_fintype_card]
  simp [T,pow_mul]

abbrev Maximal (O : Subring A) (m : ℕ) := compactGroup O (m+m)
def Decomposes (O : Subring A) (m : ℕ) := ∀ g : Big m A, ∃ a b : GlobalSeries.H m A,
  ∃ u ∈ Mid A m, ∃ k ∈ Maximal O m, g = pair a b * u * k

lemma compact_rad {v k : Big m A} (hv : v ∈ Mid A m) (hk : k ∈ Maximal O m) :
    lattice (Maximal O m) (Mid A m) (v*k) = lattice (Maximal O m) (Mid A m) 1 := by
  ext x
  have he : x.val*v = v*x.val := congrArg Subtype.val (radicals_commute x (⟨v,hv⟩ : Mid A m))
  rw [lattice_mem,lattice_mem,inv_one,one_mul,mul_one]
  have he' : (v*k)⁻¹*x.val*(v*k) = k⁻¹*x.val*k := by
    rw [mul_inv_rev,mul_assoc,← mul_assoc x.val,he]
    group
  rw [he',mul_assoc,Subgroup.mul_mem_cancel_left _ (Subgroup.inv_mem _ hk),Subgroup.mul_mem_cancel_right _ hk]

theorem compare_idx (hi : Decomposes O m) (g : Big m A) (z : Aˣ) :
    ∃ e : Mid A m ≃* Mid A m,
      lattice (Maximal O m) (Mid A m) g = (localL O m 1).map e.toMonoidHom ∧
      lattice (Maximal O m) (Mid A m) (shift m z * g) = (localL O m z).map e.toMonoidHom := by
  obtain ⟨a,b,v,hv,k,hk,rfl⟩ := hi g
  have ha : pair a b ∈ Para m A := levi_le (pair_mem _ _)
  let e := action radical_normal ha
  refine ⟨e,?_,?_⟩
  · rw [mul_assoc,move_lattice radical_normal ha,compact_rad hv hk,localL,shift_one]
  · rw [mul_assoc (pair a b),← mul_assoc,shift_comm,mul_assoc,move_lattice radical_normal ha,
      move_lattice radical_normal (shift_mem m z),compact_rad hv hk]
    have ee := move_lattice (K := Maximal O m) radical_normal (shift_mem m z) 1
    rw [mul_one] at ee
    rw [← ee]

variable {F : Type} [Field F] {φ : F →+* A}

theorem change_scalar (hi : Decomposes O m)
    (hj : ∀ g, Finite (Unfold.J (rationals φ (m+m)) (Maximal O m) (Mid A m) g))
    (hz : z.val ∈ O) (g : Big m A) :
    (idx O m z : ℂ) * massN φ (Maximal O m) (shift m z * g) = massN φ (Maximal O m) g := by
  obtain ⟨e,he,hg⟩ := compare_idx hi g z
  let a := shift m z * g
  let N := Mid A m
  let B := Maximal O m
  have h : lattice B N a ≤ lattice B N g := by
    rw [hg,he]
    exact Subgroup.map_mono (local_le hz)
  have eq : (lattice B N a).relIndex (lattice B N g) = idx O m z := by
    rw [hg,he,Subgroup.relIndex_map_map_of_injective _ _ e.injective]
    rfl
  rw [← eq]
  exact @refine_density _ _ _ _ radicals_commute _ h (hj _) (hj _)

end
end ScaleMeasure

/- Inlined from the local atk_lang_v2_p1W/Periods.lean. -/
namespace ScaleMeasure
open GlobalSeries AdelicHN IsDedekindDomain
open scoped Classical
noncomputable section

variable {R S F A : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
  [Field F] [Algebra R F] [IsFractionRing R F] [Algebra S F] [IsFractionRing S F]
  [CommRing A] {m : ℕ}

def scalar (φ : F →+* A) (x : Fˣ) : Aˣ := Units.map φ.toMonoidHom x

lemma central_rat (φ : F →+* A) (x : Fˣ) :
    central m (scalar φ x) ∈ rationals φ m := by
  refine ⟨central m x,Units.ext ?_⟩
  change (Matrix.diagonal (fun _ : Fin m => x.val)).map φ =
    Matrix.diagonal (fun _ => φ x.val)
  ext i j
  simp [Matrix.diagonal_apply,apply_ite φ]

lemma central_max {O : Subring A} {z : Aˣ} (hz : z.val ∈ O) (hi : z.inv ∈ O) :
    central m z ∈ compactGroup O m := by
  rw [mem_compact]
  constructor
  · intro i j
    change Matrix.diagonal (fun _ : Fin m => z.val) i j ∈ O
    rw [Matrix.diagonal_apply]
    split <;> [exact hz; exact O.zero_mem]
  · intro i j
    change Matrix.diagonal (fun _ : Fin m => z.inv) i j ∈ O
    rw [Matrix.diagonal_apply]
    split <;> [exact hi; exact O.zero_mem]

lemma det_one_by_one (x : GlobalSeries.H 1 A) :
    (Matrix.GeneralLinearGroup.det x).val = x.val 0 0 := Matrix.det_fin_one _

lemma det_central_one (z : Aˣ) : Matrix.GeneralLinearGroup.det (central 1 z) = z := by
  apply Units.ext
  rw [det_one_by_one]
  exact Matrix.diagonal_apply_eq _ _

lemma det_map_one (φ : F →+* A) (x : GlobalSeries.H 1 F) :
    Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map φ x) =
      scalar φ (Matrix.GeneralLinearGroup.det x) := by
  apply Units.ext
  change (Matrix.GeneralLinearGroup.det _).val = φ (Matrix.GeneralLinearGroup.det x).val
  rw [det_one_by_one,det_one_by_one]
  rfl

lemma det_unit_one {O : Subring A} {k : GlobalSeries.H 1 A} (hk : k ∈ compactGroup O 1) :
    (Matrix.GeneralLinearGroup.det k).val ∈ O ∧ (Matrix.GeneralLinearGroup.det k).inv ∈ O := by
  have aux {x : GlobalSeries.H 1 A} (hx : x ∈ compactGroup O 1) :
      (Matrix.GeneralLinearGroup.det x).val ∈ O := by
    rw [det_one_by_one]
    exact ((mem_compact O _).mp hx).1 _ _
  have h := aux (Subgroup.inv_mem _ hk)
  rw [map_inv] at h
  exact ⟨aux hk,h⟩

set_option maxHeartbeats 650000 in
lemma period {u : (Adele R S F)ˣ} {D : GlobalSeries.H 1 (Adele R S F) → Space F 1 → ℤ}
    (hf : frameProperty 1 u D)
    (B : Subgroup (Adele R S F)ˣ) (hu : u ∈ B)
    (hr : ∀ x : Fˣ, scalar (AdelicHN.diag R S) x ∈ B)
    (hk : ∀ v : (Adele R S F)ˣ, v.val ∈ integers R S F → v.inv ∈ integers R S F → v ∈ B)
    (z : (Adele R S F)ˣ) : ∃ n : ℕ, 0 < n ∧ z ^ n ∈ B := by
  obtain ⟨T,a,c,_,cov⟩ := hf
  have h (n : ℕ) : ∃ t : ↥T, ∃ b ∈ B, z^n = Matrix.GeneralLinearGroup.det t.val * b := by
    obtain ⟨l,_,_,_,_,⟨g,rfl⟩,t,ht,k,hk',e⟩ := cov (central 1 (z^n))
    have he := congrArg Matrix.GeneralLinearGroup.det e
    have hscale : scaleDiag u l = central 1 (u ^ l 0) :=
      congrArg torus (funext (fun i => congrArg (fun j => u ^ l j) (Subsingleton.elim i 0)))
    rw [det_central_one,hscale,map_mul,map_mul,map_mul,det_central_one,det_map_one] at he
    obtain ⟨hi,hj⟩ := det_unit_one hk'
    refine ⟨⟨t,ht⟩,_,B.mul_mem (B.mul_mem (hr (Matrix.GeneralLinearGroup.det g)) (B.zpow_mem hu (l 0))) (hk _ hi hj),?_⟩
    exact he.trans (by rw [mul_comm _ (Matrix.GeneralLinearGroup.det t),mul_assoc])
  choose t b hb eq using h
  obtain ⟨i,j,hij,he⟩ := Finite.exists_ne_map_eq_of_infinite t
  have aux (i j : ℕ) (hlt : i < j) (ht : t i = t j) : ∃ n : ℕ, 0 < n ∧ z^n ∈ B := by
    refine ⟨j-i,by omega,?_⟩
    have ht' : z^(j-i) = b j * (b i)⁻¹ := by
      rw [← div_eq_mul_inv,show z^(j-i) = z^j / z^i by symm; apply div_eq_iff_eq_mul.mpr; exact (show z^j = z^(j-i) * z^i by rw [← pow_add,Nat.sub_add_cancel hlt.le]),eq j,eq i,ht,mul_div_mul_left_eq_div]
    rw [ht']
    exact B.mul_mem (hb _) (B.inv_mem (hb _))
  rcases hij.lt_or_gt with hl|hl
  · exact aux i j hl he
  · exact aux j i hl he.symm

end
end ScaleMeasure

/- Inlined from the local atk_lang_v2_p1W/Scaling.lean. -/
namespace ScaleMeasure
open GlobalSeries AdelicHN ConstantTerm StripMeasure IsDedekindDomain
open scoped Classical
noncomputable section
variable {A : Type} [CommRing A] {m : ℕ}

def good (M : Big m A → ℂ) (c : Aˣ →* ℂ) : Subgroup Aˣ where
  carrier := {z | ∀ g, M (shift m z * g) = c z * M g}
  one_mem' := by
    intro g
    rw [shift_one,one_mul,map_one,one_mul]
  mul_mem' := by
    intro a b ha hb g
    rw [shift_mul,mul_assoc,ha,hb,map_mul,mul_assoc]
  inv_mem' := by
    intro a ha g
    have e := ha (shift m a⁻¹ * g)
    rw [← mul_assoc,← shift_mul,mul_inv_cancel,shift_one,one_mul] at e
    rw [e,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

lemma positive_root {q r : ℕ} {d : ℤ} {n : ℕ} (hn : 0 < n)
    (e : ((r : ℂ) * (q : ℂ)^d)^n = 1) : (r : ℂ) * (q : ℂ)^d = 1 := by
  have he : ((r : ℝ) * (q : ℝ)^d)^n = 1^n := by
    apply Complex.ofReal_injective
    rw [one_pow,Complex.ofReal_pow,Complex.ofReal_mul,Complex.ofReal_zpow,
      Complex.ofReal_natCast,Complex.ofReal_natCast,Complex.ofReal_one,e]
  have h := (pow_left_inj₀ (by positivity) (by positivity) hn.ne').mp he
  simpa only [Complex.ofReal_mul,Complex.ofReal_zpow,Complex.ofReal_natCast,Complex.ofReal_one] using congrArg Complex.ofReal h

lemma from_power {M : Big m A → ℂ} {c : Aˣ →* ℂ} {z : Aˣ}
    {q r : ℕ} {d : ℤ} (hc : c z = (q : ℂ)^d)
    (hi : ∀ g, (r : ℂ) * M (shift m z * g) = M g)
    {n : ℕ} (hn : 0 < n) (hb : z^n ∈ good M c) : z ∈ good M c := by
  intro g
  have step (j : ℕ) : (r : ℂ)^j * M (shift m (z^j)*g) = M g := by
    induction j with
    | zero => rw [pow_zero,pow_zero,shift_one,one_mul,one_mul]
    | succ j ih =>
      rw [pow_succ,pow_succ',shift_mul,mul_assoc (shift m z),mul_assoc,hi,ih]
  have e := step n
  have b : M (shift m (z^n)*g) = c (z^n) * M g := hb g
  rw [b,map_pow,hc,← mul_assoc,← mul_pow] at e
  by_cases h : M g = 0
  · have t := hi g
    by_cases hr : r = 0
    · have hm (x : Big m A) : M x = 0 := by simpa [hr] using (hi x).symm
      rw [hm,h,mul_zero]
    rw [h,mul_zero]
    exact (mul_eq_zero.mp (t.trans h)).resolve_left (Nat.cast_ne_zero.mpr hr)
  have fact := positive_root hn (mul_right_cancel₀ h (e.trans (one_mul _).symm))
  rw [hc,← hi g,← mul_assoc,mul_comm _ (r : ℂ),fact,one_mul]

lemma unit_index {O : Subring A} {z : Aˣ} (hz : z.val ∈ O) (hi : z.inv ∈ O) :
    idx O m z = 1 := by
  have e : localL O m z = localL O m 1 := by
    refine le_antisymm (local_le hz) ?_
    intro u hu
    obtain ⟨X,rfl⟩ := root_surj u
    rw [root_mem]
    rw [root_unit] at hu
    exact fun i j => O.mul_mem hi (hu i j)
  rw [idx,e,Subgroup.relIndex_self]

end
end ScaleMeasure
