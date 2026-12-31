import Mathlib
namespace GK1361
open Matrix

private theorem minor {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (A : Matrix J I (ZMod 2)) (h : ∀ x, A *ᵥ x = 0 → x = 0) :
    ∃ f : I → J, (A.submatrix f id).det ≠ 0 := by
  classical
  have inj : Function.Injective A.mulVec := by
    intro v w e
    exact sub_eq_zero.mp (h (v-w) (by rw [mulVec_sub,e,sub_self]))
  have hr : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range A.row)) =
      Fintype.card I := by
    rw [← A.rank_eq_finrank_span_row, A.rank_eq_finrank_span_cols]
    exact (linearIndependent_iff_card_eq_finrank_span.mp (mulVec_injective_iff.mp inj)).symm
  obtain ⟨S,hS,he,hi⟩ := exists_linearIndependent (ZMod 2) (Set.range A.row)
  let : Fintype S := Fintype.ofFinite _
  have hc : Fintype.card S = Fintype.card I := by
    have h' := linearIndependent_iff_card_eq_finrank_span.mp hi
    rw [Set.finrank, Subtype.range_val, he, hr] at h'
    exact h'
  let e : I ≃ S := Fintype.equivOfCardEq hc.symm
  have hw (i : I) : ∃ j : J, A.row j = (e i).val := hS (e i).property
  choose f hf using hw
  refine ⟨f, nonsingular_iff_det_ne_zero.mp (.of_linearIndependent_row ?_)⟩
  have heq : (A.submatrix f id).row = (Subtype.val : S → _) ∘ e := funext hf
  rw [heq]
  exact hi.comp e e.injective

private theorem det_bound {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℤ)
    (h : ∀ i j, (A i j).natAbs ≤ 2) :
    A.det.natAbs ≤ 2 ^ Fintype.card I * (Fintype.card I).factorial := by
  rw [det_apply']
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm I, 2 ^ Fintype.card I := by
      refine Finset.sum_le_sum fun σ _ => ?_
      have hu (u : ℤˣ) : (u : ℤ).natAbs = 1 := by
        rcases Int.units_eq_one_or u with rfl|rfl <;> simp
      rw [Int.natAbs_mul]
      simp only [Int.cast_id, hu, one_mul, Int.natAbs_prod]
      simpa using (Finset.prod_le_prod (s := Finset.univ)
        (fun i _ => h (σ i) i))
    _ = _ := by simp [Fintype.card_perm, Nat.mul_comm]

private def Z (x : ℝ) := ∃ z : ℤ, x = z

private theorem scale {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℤ)
    (w : I → ℝ) (h : ∀ d, Z ((A.map (Int.castRingHom ℝ) *ᵥ w) d)) :
    ∀ i, Z ((A.det.natAbs:ℝ) * w i) := by
  choose v hv using h
  let φ := Int.castRingHom ℝ
  have he : A.map φ *ᵥ w = φ ∘ v := funext hv
  have aux : A.adjugate.map φ *ᵥ A.map φ *ᵥ w = φ A.det • w := by
    rw [Matrix.mulVec_mulVec]
    change (φ.mapMatrix A.adjugate * φ.mapMatrix A) *ᵥ w = _
    rw [← map_mul, Matrix.adjugate_mul, RingHom.mapMatrix_apply, Matrix.map_smul,
      Matrix.map_one, Matrix.smul_mulVec, Matrix.one_mulVec] <;> simp [φ, Int.cast_smul_eq_zsmul]
  intro i
  have hh := congrFun aux i
  rw [he, ← φ.map_mulVec] at hh
  change ((A.adjugate *ᵥ v) i:ℝ) = (A.det:ℝ) * w i at hh
  have e : (A.det.natAbs:ℝ) = |(A.det:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [e]
  rcases le_total 0 (A.det:ℝ) with ha|ha
  · rw [abs_of_nonneg ha]
    exact ⟨_,hh.symm⟩
  · rw [abs_of_nonpos ha,neg_mul,←hh]
    exact ⟨-((A.adjugate *ᵥ v) i),by simp⟩

private theorem descend {I J : Type} [Fintype I]
    (A : Matrix J I ℤ) (w : I → ℝ)
    (h : ∀ d, Z (∑ i, (A d i:ℝ) * w i)) (B : ℕ)
    (test : ∀ p : ℕ, p.Prime → p ≤ B → ∀ z : I → ℤ,
      (∀ d, (p:ℤ) ∣ ∑ i, A d i * z i) → ∀ i, (p:ℤ) ∣ z i)
    (n : ℕ) (hn : 0 < n) (hn' : n ≤ B)
    (hw : ∀ i, Z ((n:ℝ) * w i)) : ∀ i, Z (w i) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · simpa [h1] using hw
    obtain ⟨p,hp,q,rfl⟩ := Nat.exists_prime_and_dvd h1
    have hq : 0 < q := Nat.pos_of_mul_pos_left hn
    have hql : q < p*q := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hq
    have hpb : p ≤ B := (Nat.le_mul_of_pos_right _ hq).trans hn'
    apply ih q hql hq (hql.le.trans hn')
    choose z hz using hw
    have he (d : J) : (p:ℤ) ∣ ∑ i, A d i * z i := by
      obtain ⟨r,hr⟩ := h d
      refine ⟨(q:ℤ)*r,?_⟩
      apply Int.cast_injective (α := ℝ)
      push_cast
      rw [←hr,Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [←hz]
      push_cast
      ring
    intro i
    obtain ⟨r,hr⟩ := test p hp hpb z he i
    refine ⟨r,?_⟩
    apply mul_left_cancel₀ (show (p:ℝ) ≠ 0 by exact_mod_cast hp.ne_zero)
    have e := hz i
    rw [hr] at e
    push_cast at e
    rwa [←mul_assoc]

private theorem reduce {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix J I ℤ) (hb : ∀ d i, (A d i).natAbs ≤ 2)
    (w : I → ℝ) (h : ∀ d, Z (∑ i, (A d i:ℝ) * w i))
    (B : ℕ) (hB : 2 ^ Fintype.card I * (Fintype.card I).factorial ≤ B)
    (test : ∀ p : ℕ, p.Prime → p ≤ B → ∀ z : I → ℤ,
      (∀ d, (p:ℤ) ∣ ∑ i, A d i * z i) → ∀ i, (p:ℤ) ∣ z i) :
    ∀ i, Z (w i) := by
  classical
  cases isEmpty_or_nonempty I with
  | inl hi => exact isEmptyElim
  | inr hi =>
    have h2 : 2 ≤ B := by
      have h' := Nat.pow_le_pow_right (n:=2) (by decide) (Fintype.card_pos (α:=I))
      exact (show 2 ≤ 2 ^ Fintype.card I by simpa using h').trans
        ((Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)).trans hB)
    let φ := Int.castRingHom (ZMod 2)
    have inj (v : I → ZMod 2) (hv : A.map φ *ᵥ v = 0) : v = 0 := by
      let z : I → ℤ := fun i => (v i).cast
      have ve : φ ∘ z = v := funext fun i => ZMod.intCast_zmod_cast (v i)
      have ht (d : J) : ((2:ℕ):ℤ) ∣ ∑ i, A d i * z i := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        change φ ((A *ᵥ z) d) = 0
        rw [φ.map_mulVec,ve,hv]
        rfl
      funext i
      rw [←ve]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr
        (test 2 Nat.prime_two h2 z ht i)
    obtain ⟨f,hf⟩ := minor _ inj
    let U := A.submatrix f id
    have hn : U.det ≠ 0 := by
      intro hz
      exact hf (show (φ.mapMatrix U).det = 0 by rw [←φ.map_det,hz,map_zero])
    apply descend A w h B test U.det.natAbs (Int.natAbs_pos.mpr hn)
      ((det_bound U (fun i j => hb (f i) j)).trans hB)
    exact scale U w (fun i => h (f i))

private theorem two (P : Finset ℕ) (x d : ℕ) :
    (P.filter fun p => Nat.dist p x = d).card ≤ 2 := by
  have hs : (P.filter fun p => Nat.dist p x = d) ⊆ {x-d,x+d} := by
    intro p hp
    have e := (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases le_total p x with h|h
    · rw [Nat.dist_eq_sub_of_le h] at e
      omega
    · rw [Nat.dist_eq_sub_of_le_right h] at e
      omega
  exact (Finset.card_le_card hs).trans ((Finset.card_insert_le _ _).trans (by simp))

private theorem divZ (a : ℤ) (p : ℕ) (hp : p.Prime) :
    Z ((a:ℝ) / p) ↔ (p:ℤ) ∣ a := by
  have hh : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩
    apply Int.cast_injective (α:=ℝ)
    push_cast
    rwa [mul_comm, ←div_eq_iff hh]
  · rintro ⟨k,rfl⟩
    refine ⟨k,?_⟩
    push_cast
    rw [mul_comm,div_eq_iff hh]

private theorem cut {E F J : Finset ℕ} (hf : F ⊆ E)
    (C : ℕ → ℕ → ℤ) (hc : ∀ d i, (C d i).natAbs ≤ 2)
    (w : ℕ → ℝ) (hw : ∀ x ∈ F, Z (w x))
    (hh : ∀ d ∈ J, Z (∑ x ∈ E, (C d x:ℝ)*w x))
    (test : ∀ p : ℕ, p.Prime → p ≤ 2^(E \ F).card * (E \ F).card.factorial →
      ∀ z : ℕ → ℤ, (∀ i ∈ F, (p:ℤ) ∣ z i) →
      (∀ d ∈ J, (p:ℤ) ∣ ∑ x ∈ E, C d x * z x) → ∀ i ∈ E, (p:ℤ) ∣ z i) :
    ∀ i ∈ E, Z (w i) := by
  classical
  let G := E \ F
  let A : Matrix J G ℤ := Matrix.of fun d i => C d.val i.val
  have h (d : J) : Z (∑ i : G, (A d i:ℝ) * w i.val) := by
    obtain ⟨b,hb⟩ := hh d.val d.property
    have ex (i : ℕ) : ∃ z : ℤ, i ∈ F → w i = z := by
      by_cases hi : i ∈ F
      · obtain ⟨z,hz⟩ := hw i hi
        exact ⟨z,fun _ => hz⟩
      exact ⟨0,fun h => (hi h).elim⟩
    choose v hv using ex
    refine ⟨b - ∑ x ∈ F, C d.val x * v x,?_⟩
    push_cast
    rw [←hb,←Finset.sum_sdiff hf]
    have hh' : (∑ x ∈ F, (C d.val x:ℝ) * v x) = ∑ x ∈ F, (C d.val x:ℝ) * w x :=
      Finset.sum_congr rfl (fun i hi => by rw [hv i hi])
    rw [hh',add_sub_cancel_right]
    exact Finset.sum_attach G (fun i => (C d.val i:ℝ) * w i)
  have ht (p : ℕ) (hp : p.Prime) (hp' : p ≤ 2^G.card * G.card.factorial)
      (z : G → ℤ) (hz : ∀ d, (p:ℤ) ∣ ∑ i, A d i * z i) : ∀ i, (p:ℤ) ∣ z i := by
    let v : ℕ → ℤ := fun i => if h : i ∈ G then z ⟨i,h⟩ else 0
    have hv (i : ℕ) (hi : i ∈ F) : v i = 0 := dite_eq_right (fun h => (Finset.mem_sdiff.mp h).2 hi)
    have hv' (i : G) : v i.val = z i := dite_eq_left i.property
    have hE (d : ℕ) (hd : d ∈ J) : (p:ℤ) ∣ ∑ x ∈ E, C d x * v x := by
      rw [← Finset.sum_sdiff hf,
        Finset.sum_eq_zero (s:=F) (fun i hi => by rw [hv i hi,mul_zero]), add_zero,
        ←Finset.sum_attach G]
      have ha := hz ⟨d,hd⟩
      simp only [hv']
      exact ha
    intro i
    rw [←hv' i]
    exact test p hp hp' v (fun j hj => by rw [hv j hj]; exact dvd_zero _)
      hE i.val (Finset.mem_sdiff.mp i.property).1
  intro i hi
  by_cases hr : i ∈ F
  · exact hw i hr
  exact reduce A (fun d j => hc d.val j.val) (fun j => w j.val) h
    (2^G.card * G.card.factorial) (by simp) ht ⟨i,Finset.mem_sdiff.mpr ⟨hi,hr⟩⟩
end GK1361

open GK1361

theorem Conjectures.TriangleLogSaving.Gk01 : (open scoped Classical in
∀ n : ℕ, ∀ P Q E : Finset ℕ, P ∪ Q ∪ E ⊆ Finset.Icc 0 n →
 Disjoint P Q → Disjoint (P ∪ Q) E → P.Nonempty → P.card = Q.card →
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let Z := fun t : ℝ => ∃ a : ℤ, t = (a:ℝ)
let saturate := fun F : Finset ℕ => ∀ w : ℕ → ℝ,
  (∀ x ∈ F, Z (w x)) → (∀ d ∈ J, Z (∑ x ∈ E, M d x * w x)) →
  ∀ x ∈ E, Z (w x)
let C := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℤ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℤ)
let test := fun (p : ℕ) (F : Finset ℕ) => ∀ z : ℕ → ℤ,
  (∀ x ∈ F, (p:ℤ) ∣ z x) →
  (∀ d ∈ J, (p:ℤ) ∣ ∑ x ∈ E, C d x * z x) →
  ∀ x ∈ E, (p:ℤ) ∣ z x
∀ F ⊆ E, let m := (E \ F).card
 saturate F ↔ ∀ p : ℕ, p.Prime → p ≤ 2^m * Nat.factorial m → test p F) := by
  intro n P Q E _ _ _ _ _ M J Z sat C test F hf m
  have cm (d i : ℕ) : (C d i:ℝ) = M d i := by simp [C,M]
  constructor
  · intro hs p hp _ z hz h i hi
    apply (divZ (z i) p hp).mp
    apply hs (fun j => (z j:ℝ) / p) (fun j hj => (divZ (z j) p hp).mpr (hz j hj)) _ i hi
    intro d hd
    have e := (divZ _ p hp).mpr (h d hd)
    unfold GK1361.Z at e
    push_cast at e
    simpa only [cm,Finset.sum_div,mul_div_assoc] using e
  · intro ht w hw h
    apply cut (J:=J) hf C _ w hw _ ht
    · intro d i
      have hp := two P i d
      have hq := two Q i d
      dsimp only [C]
      omega
    · intro d hd
      simp only [cm]
      exact h d hd
