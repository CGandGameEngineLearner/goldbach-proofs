import Conjectures.Goldbach.DswBreachCut.ProgressionEstimate

/- Marks -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Overlap
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open Conjectures.Goldbach.DswProp26Analytic
open FruitG1.CommonEnergy ShortProduct
variable {j L : ℕ} {P R : M F z} {N A a u x : F[X]} {C : M F k} {S : Finset (M F z)}


def sealedAt (j : ℕ) (h : F[X]) (P : F[X]) : Prop :=
  IsCoprime P h ∧ ∀ G ∈ monicDivisors P, G ≠ 1 → j ≤ G.natDegree

omit [Fintype F] in
lemma common_long (hp : sealedAt j h P.val) (hne : ¬ IsCoprime P.val R.val) :
    ∃ G ∈ monicDivisors P.val, j ≤ G.natDegree ∧ G ∣ R.val := by
  obtain ⟨hg,hr,t,t',he⟩ := content_spec P.property.1 R.val
  refine ⟨_,hg,hp.2 _ hg ?_,hr⟩
  intro e
  apply hne
  exact IsCoprime.symm ⟨t,t',he.symm.trans e⟩

omit [Fintype F] in
lemma small_unit (hp : sealedAt j h P.val) (hk : k < j) (C : M F k) :
    IsCoprime C.val P.val := by
  obtain ⟨hg,hd,t,t',he⟩ := content_spec P.property.1 C.val
  refine ⟨t,t',he.symm.trans ?_⟩
  by_contra hn
  have ht := natDegree_le_of_dvd hd C.property.1.ne_zero
  rw [C.property.2] at ht
  exact hk.not_ge ((hp.2 _ hg hn).trans ht)

lemma character_value (hn : N.Monic) (hH : 0 < H) (hd : N.natDegree = d+H)
    (hψ : ψ ≠ 1) (A : V F N.natDegree) :
    ‖kernel ψ H N A.val‖ =
      if A.val ∈ M F d then (Fintype.card F:ℝ)^H-1 else 1 := by
  have hs := monic_box_orthogonality_of_nontrivial_char F ψ hψ (Q := N) (x := A.val)
    (D := N.natDegree) (d := d) ⟨hn,rfl⟩ (by omega)
  have hm : degree A.val < degree N := by
    rw [degree_eq_natDegree hn.ne_zero]; exact mem_degreeLT.mp A.property
  rw [(modByMonic_eq_self_iff hn).mpr hm,show N.natDegree-d = H by omega] at hs
  have herase : (univ : Finset (V F H)).erase 0 = frequencies F H := by
    ext t; simp only [frequencies,mem_erase,mem_univ,and_true,mem_filter,true_and]
    exact ⟨fun f hz => f (Subtype.ext hz),fun f hz => f (congrArg Subtype.val hz)⟩
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : V F H)),herase] at hs
  have hq : (Fintype.card F:ℂ)^H ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hzero : ψ (-((0 : V F H).val.coeff (H-1))) *
      residueChar F ψ N ((0 : V F H).val*A.val) = 1 := by
    change ψ (-(0:F)) * residueChar F ψ N (0*A.val) = 1
    rw [neg_zero,zero_mul,ψ.map_zero_eq_one,residueChar_zero,one_mul]
  rw [hzero] at hs
  replace hs := congrArg (fun a => (Fintype.card F:ℂ)^H * a) hs
  rw [mul_inv_cancel_left₀ hq] at hs
  change ((Fintype.card F:ℂ)^H * (if A.val ∈ M F d then (1:ℂ) else 0)) =
    1 + kernel ψ H N A.val at hs
  rw [← sub_eq_iff_eq_add'.mpr hs]
  split
  · rw [mul_one,← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_one,
      ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
    exact sub_nonneg.mpr (one_le_pow₀ (Nat.one_le_cast.mpr Fintype.card_pos))
  · simp

def mark (d : ℕ) (N x h u : F[X]) (P : F[X]) (A : F[X]) : Prop :=
  A ∈ M F d ∧ N ∣ A-u ∧ P*N ∣ A*x-h

lemma marked (hn : N.Monic) (hp : sealedAt j h P.val) (hk : k < j)
    (hψ : ψ ≠ 1) (hH : 0 < H) (hd : z+N.natDegree = d+H) (ha : N ∣ a*C.val-x)
    (hh : 1 < ‖weighted ψ H P.val N C.val x h a u‖) :
    ‖weighted ψ H P.val N C.val x h a u‖ = (Fintype.card F:ℝ)^H-1 ∧
      ∃ A, mark d N x (C.val*h) u P.val A := by
  have hs := lift_exists P.property.1 hn (small_unit hp hk C) ha
  obtain ⟨hy,hya⟩ := Classical.choose_spec hs
  have hdv := (mem_filter.mp hy).2
  rw [weighted_eq P.property.1 hn (small_unit hp hk C) hdv hya] at hh ⊢
  have hne := ne_of_gt (lt_trans zero_lt_one hh)
  rw [ne_eq,norm_eq_zero] at hne
  obtain ⟨A,ha',_⟩ := exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨ha'',hu⟩ := mem_filter.mp ha'
  have hv := (mem_filter.mp ha'').2
  rw [entry_eq P.property.1 hn hp.1 hv hu] at hh ⊢
  have he := character_value (P.property.1.mul hn) hH (d := d)
    (by rw [P.property.1.natDegree_mul hn,P.property.2,hd]) hψ A
  rw [he] at hh ⊢
  split at hh
  · rename_i hm
    refine ⟨ite_eq_left hm,A.val,hm,hu,?_⟩
    have hl := dvd_sub (dvd_mul_of_dvd_right hv C.val) (dvd_mul_of_dvd_right hdv A.val)
    convert hl using 1
    ring
  · exact False.elim (lt_irrefl _ hh)


omit [Fintype F] in
lemma mark_unique {A' : F[X]} (hn : N.Monic) (hp : sealedAt j h P.val) (hk : k < j)
    (hje : d ≤ j+N.natDegree) (hne : ¬ IsCoprime P.val R.val)
    (ha : mark d N x (C.val*h) u P.val A) (ha' : mark d N x (C.val*h) u R.val A') :
    A = A' := by
  obtain ⟨G,hg,hj,hr⟩ := common_long hp hne
  obtain ⟨hm,hg'⟩ := (mem_monicDivisors_iff P.property.1.ne_zero).mp hg
  have h₁ := dvd_trans (mul_dvd_mul hg' (dvd_refl N)) ha.2.2
  have h₂ := dvd_trans (mul_dvd_mul hr (dvd_refl N)) ha'.2.2
  have hc := ((small_unit hp hk C).symm.mul_right hp.1).of_isCoprime_of_dvd_left hg'
  have hu := coprime_of_solution hc ((dvd_mul_right G N).trans h₁)
  have ht := unique_lift hn hu h₁ h₂
    (by simpa only [sub_sub_sub_cancel_right] using dvd_sub ha.2.1 ha'.2.1)
  have hd : A-A' ∈ V F d := by
    simpa only [sub_sub_sub_cancel_right] using (V F d).sub_mem
      ((mem_M_iff_sub_X_pow_mem_V F).mp ha.1) ((mem_M_iff_sub_X_pow_mem_V F).mp ha'.1)
  exact sub_eq_zero.mp (short_zero_of_dvd (hm.mul hn).ne_zero rfl
    (LT_mono (by rw [hm.natDegree_mul hn]; omega) hd) ht)

def adjacent (S : Finset (M F z)) (P : M F z) :=
  S.filter (fun R => ¬ IsCoprime P.val R.val)

lemma adjacent_card (hp : sealedAt j h P.val) (bud : Budget F n e B)
    (hz : z ≤ 20*n) (hjp : z ≤ j+H) (S : Finset (M F z)) :
    ((adjacent S P).card:ℝ) ≤ (B:ℝ)*(Fintype.card F:ℝ)^H := by
  let T := (monicDivisors P.val).filter fun G => j ≤ G.natDegree
  let f := fun G : F[X] => univ.filter fun R : M F z => G ∣ R.val
  have hsub : adjacent S P ⊆ T.biUnion f := by
    intro R hr
    obtain ⟨G,hg,hj,hd⟩ := common_long hp (mem_filter.mp hr).2
    exact mem_biUnion.mpr ⟨G,mem_filter.mpr ⟨hg,hj⟩,mem_filter.mpr ⟨mem_univ _,hd⟩⟩
  have hle : (adjacent S P).card ≤ B*(Fintype.card F)^H := by
    apply (card_le_card hsub).trans
    apply card_biUnion_le.trans
    apply le_trans (b := ∑ _G ∈ T, (Fintype.card F)^H)
    · refine sum_le_sum fun G hG => ?_
      obtain ⟨hg,hj⟩ := mem_filter.mp hG
      obtain ⟨hm,hd⟩ := (mem_monicDivisors_iff P.property.1.ne_zero).mp hg
      have hg' := natDegree_le_of_dvd hd P.property.1.ne_zero
      rw [P.property.2] at hg'
      unfold f
      rw [card_M_dvd_eq hm hg']
      exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
    · rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans
        (bud.loss _ P.property.1.ne_zero (by rw [P.property.2]; exact hz)))
  exact_mod_cast hle

end DswBreach.Overlap
end
end

/- MarkRows -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Overlap
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open FruitG1.CommonEnergy ShortProduct
variable {j L : ℕ} {P R : M F z} {N A a u x : F[X]} {C : M F k} {S : Finset (M F z)}


def exceptional (N x T u : F[X]) : Prop :=
  ∃ A ∈ monicDivisors T, A*x=T ∧ N ∣ A-u

def height (ψ : AddChar F ℂ) (H : ℕ) (N c x h a u : F[X]) (P : M F z) : ℝ :=
  ‖weighted ψ H P.val N c x h a u‖

lemma regular (hn : N.Monic) (hS : ∀ P ∈ S, sealedAt j h P.val)
    (hk : k < j) (hψ : ψ ≠ 1) (hH : 0 < H) (hd : z+N.natDegree = d+H)
    (hje : z ≤ j+H) (ha : N ∣ a*C.val-x) (hp : P ∈ S)
    (bud : Budget F n e B) (hx : x.natDegree+d ≤ 20*n) (hb : k+h.natDegree ≤ 20*n)
    (hh : h ≠ 0) (he : ¬exceptional N x (C.val*h) u)
    (hhp : 1 < height ψ H N C.val x h a u P) :
    ((adjacent S P).filter fun R => 1 < height ψ H N C.val x h a u R).card ≤ B := by
  obtain ⟨_,A,hA⟩ := marked hn (hS _ hp) hk hψ hH hd ha hhp
  have hT : C.val*h ≠ 0 := mul_ne_zero C.property.1.ne_zero hh
  have hne : A*x-C.val*h ≠ 0 := by
    intro ht
    apply he
    have eq := sub_eq_zero.mp ht
    exact ⟨A,(mem_monicDivisors_iff hT).mpr ⟨hA.1.1,x,eq.symm⟩,eq,hA.2.1⟩
  have ht : (A*x-C.val*h).natDegree ≤ 20*n := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      rw [hA.1.2,add_comm]; exact hx
    · apply natDegree_mul_le.trans
      rw [C.property.2]; exact hb
  refine le_trans ?_ (bud.loss _ hne ht)
  refine card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
  intro R hR
  obtain ⟨hr,hhR⟩ := mem_filter.mp hR
  obtain ⟨hr',hne'⟩ := mem_filter.mp hr
  obtain ⟨_,A',hA'⟩ := marked hn (hS _ hr') hk hψ hH hd ha hhR
  have eq := mark_unique hn (hS _ hp) hk (by omega) hne' hA hA'
  subst A'
  exact (mem_monicDivisors_iff hne).mpr ⟨R.property.1,(dvd_mul_right _ _).trans hA'.2.2⟩

lemma hot_bound (hn : N.Monic) (hS : ∀ P ∈ S, sealedAt j h P.val)
    (hk : k < j) (hψ : ψ ≠ 1) (hH : 0 < H) (hd : z+N.natDegree = d+H)
    (hje : z ≤ j+H) (ha : N ∣ a*C.val-x) (hp : P ∈ S)
    (bud : Budget F n e B) (hx : x.natDegree+d ≤ 20*n) (hb : k+h.natDegree ≤ 20*n)
    (hz : z ≤ 20*n) (hh : h ≠ 0) (hhp : 1 < height ψ H N C.val x h a u P) :
    height ψ H N C.val x h a u P * (∑ R ∈ adjacent S P, height ψ H N C.val x h a u R) ≤
      4*B * height ψ H N C.val x h a u P ^ 2 +
        (if exceptional N x (C.val*h) u then (Fintype.card F:ℝ)^(z+2*H) else 0) := by
  have heq := (marked hn (hS _ hp) hk hψ hH hd ha hhp).1
  let f := fun R : M F z => height ψ H N C.val x h a u R
  let T := (adjacent S P).filter fun R => 1 < f R
  let q := (Fintype.card F:ℝ)
  have hf : f P = q^H-1 := heq
  have hm : 1 < f P := hhp
  have hu (R : M F z) (hr : R ∈ adjacent S P) (h : 1 < f R) : f R = q^H-1 :=
    (marked hn (hS _ (mem_filter.mp hr).1) hk hψ hH hd ha h).1
  change f P * (∑ R ∈ adjacent S P, f R) ≤ 4*B * f P ^ 2 + _
  split
  · refine le_trans (b := q^H * ((Fintype.card F:ℝ)^z*q^H)) ?_ ?_
    · apply mul_le_mul (by linarith) _ (by exact sum_nonneg fun R _ => norm_nonneg _) (by
        dsimp [q]; positivity)
      have hcar := card_le_univ (adjacent S P)
      rw [card_M] at hcar
      apply le_trans (b := ∑ _R ∈ adjacent S P, q^H)
      · exact sum_le_sum fun R hr => by
          by_cases h : 1 < f R
          · rw [hu R hr h]; linarith
          · linarith
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcar) (by dsimp [q]; positivity)
    · rw [pow_add,mul_comm 2 H,pow_mul]
      unfold q f
      nlinarith [show 0 ≤ 4*(B:ℝ)*height ψ H N C.val x h a u P ^ 2 by positivity]
  · rename_i he
    rw [add_zero]
    have ht : (T.card:ℝ) ≤ (B:ℝ) :=
      Nat.cast_le.mpr (regular hn hS hk hψ hH hd hje ha hp bud hx hb hh he hhp)
    have hrow : (∑ R ∈ adjacent S P, f R) ≤ B*q^H+B*q^H := by
      apply le_trans (b := ∑ R ∈ adjacent S P, (1 + if 1 < f R then q^H else 0))
      · refine sum_le_sum fun R hr => ?_
        split
        · rename_i ht'
          rw [hu R hr ht']; linarith
        · linarith
      rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one]
      exact add_le_add (adjacent_card (hS _ hp) bud hz hje S)
        (mul_le_mul_of_nonneg_right ht (by dsimp [q]; positivity))
    calc
      _ ≤ f P * (B*(2*f P)+B*(2*f P)) := by
        apply mul_le_mul_of_nonneg_left (hrow.trans _) (by linarith)
        exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = _ := by ring

end DswBreach.Overlap
end
end

/- MarkPairs -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Overlap
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open FruitG1.CommonEnergy ShortProduct
variable {j L : ℕ} {P R : M F z} {N A a u x : F[X]} {C : M F k} {S : Finset (M F z)}


def shared (S : Finset (M F z)) (f : M F z → M F z → ℝ) : ℝ :=
  ∑ P ∈ S, ∑ R ∈ adjacent S P, f P R

omit [Fintype F] in
lemma transpose_shared (S : Finset (M F z)) (f : M F z → M F z → ℝ) :
    shared S (fun P R => f R P) = shared S f := by
  unfold shared adjacent
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun P hp => sum_congr rfl fun R hr => ?_
  rw [isCoprime_comm]

omit [Fintype F] in
lemma shared_le (S : Finset (M F z)) (f : M F z → ℝ)
    (hf : ∀ P, 0 ≤ f P) :
    shared S (fun P R => f P * f R) ≤
      (∑ P ∈ S, ((adjacent S P).card:ℝ)) +
      2 * ∑ P ∈ S, if 1 < f P then f P * (∑ R ∈ adjacent S P, f R) else 0 := by
  let g := fun P R => if 1 < f P then f P * f R else 0
  calc
    _ ≤ shared S (fun P R => 1 + (g P R + g R P)) := by
      refine sum_le_sum fun P hp => sum_le_sum fun R hr => ?_
      have hn := mul_nonneg (hf P) (hf R)
      dsimp only [g]
      split_ifs with hP hR hR
      · nlinarith
      · linarith
      · nlinarith
      · nlinarith [mul_le_mul (le_of_not_gt hP) (le_of_not_gt hR) (hf R) zero_le_one]
    _ = (∑ P ∈ S, ((adjacent S P).card:ℝ)) +
        (shared S g + shared S (fun P R => g R P)) := by
      simp only [shared,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
    _ = _ := by
      rw [transpose_shared S g,← two_mul]
      congr 2
      refine sum_congr rfl fun P hp => ?_
      by_cases hh : 1 < f P
      · simp only [g,hh,ite_true,mul_sum]
      · simp only [g,hh,ite_false,sum_const_zero]

lemma shared_bound (hn : N.Monic) (hS : ∀ P ∈ S, sealedAt j h P.val)
    (hk : k < j) (hψ : ψ ≠ 1) (hH : 0 < H) (hd : z+N.natDegree = d+H)
    (hje : z ≤ j+H) (ha : N ∣ a*C.val-x)
    (bud : Budget F n e B) (hx : x.natDegree+d ≤ 20*n) (hb : k+h.natDegree ≤ 20*n)
    (hz : z ≤ 20*n) (hh : h ≠ 0) (u : F[X]) :
    shared S (fun P R => height ψ H N C.val x h a u P * height ψ H N C.val x h a u R) ≤
      B*(Fintype.card F:ℝ)^(z+H) + 8*B*(∑ P ∈ S, height ψ H N C.val x h a u P ^ 2) +
        2*(Fintype.card F:ℝ)^(2*z+2*H) * (if exceptional N x (C.val*h) u then 1 else 0) := by
  let f := height ψ H N C.val x h a u (z := z)
  let q := (Fintype.card F:ℝ)
  have hc : (S.card:ℝ) ≤ q^z := by
    have hcar := card_le_univ S
    rw [card_M] at hcar
    unfold q; exact_mod_cast hcar
  apply (shared_le S f (fun _ => norm_nonneg _)).trans
  have hc' : (∑ P ∈ S, ((adjacent S P).card:ℝ)) ≤ q^z * (B*q^H) := by
    apply (sum_le_sum (fun P hp => adjacent_card (hS _ hp) bud hz hje S)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have hsum : (∑ P ∈ S, if 1 < f P then f P * (∑ R ∈ adjacent S P, f R) else 0) ≤
      4*B * (∑ P ∈ S, f P ^ 2) +
        q^z * (if exceptional N x (C.val*h) u then q^(z+2*H) else 0) := by
    let E : ℝ := if exceptional N x (C.val*h) u then q^(z+2*H) else 0
    have he : 0 ≤ E := by unfold E q; split <;> positivity
    apply le_trans (b := ∑ P ∈ S, (4*B*f P ^ 2 + E))
    · refine sum_le_sum fun P hp => ?_
      split
      · rename_i ht
        exact hot_bound hn hS hk hψ hH hd hje ha hp bud hx hb hz hh ht
      · positivity
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc he)
  apply (add_le_add hc' (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 2))).trans_eq
  unfold q f
  split <;> simp only [pow_add,pow_mul,show 2*z=z+z by omega] <;> ring

end DswBreach.Overlap
end
end

/- MarkExceptions -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Overlap
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open FruitG1.CommonEnergy ShortProduct
variable {j L : ℕ} {P R : M F z} {N A a u x : F[X]} {C : M F k} {S : Finset (M F z)}


lemma exceptional_count (hn : N.Monic) (ht : C.val*h ≠ 0) (L : ℕ) :
    (∑ X : V F L, ∑ a ∈ solutions N C.val X.val, ∑ u ∈ solutions N a.val h,
      if exceptional N X.val (C.val*h) u.val then (1:ℝ) else 0) ≤
      ((monicDivisors (C.val*h)).card:ℝ) * (solutions N C.val 0).card := by
  let T := C.val*h
  let f := fun (A : F[X]) (X : V F L) (u : V F N.natDegree) =>
    if A*X.val=T ∧ N ∣ A-u.val then (1:ℝ) else 0
  refine le_trans (b := ∑ X : V F L, ∑ a ∈ solutions N C.val X.val,
    ∑ u ∈ solutions N a.val h, ∑ A ∈ monicDivisors T, f A X u) ?_ ?_
  · refine sum_le_sum fun X _ => sum_le_sum fun a _ => sum_le_sum fun u _ => ?_
    have hf : ∀ A ∈ monicDivisors T, 0 ≤ f A X u := fun A _ => by
      unfold f; split <;> norm_num
    split
    · rename_i he
      obtain ⟨A,hA,ha⟩ := he
      exact le_trans (le_of_eq (ite_eq_left ha).symm) (single_le_sum hf hA)
    · exact sum_nonneg hf
  simp_rw [sum_comm (t := monicDivisors T)]
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun A hA => ?_
  have hA0 := ((mem_monicDivisors_iff ht).mp hA).1.ne_zero
  by_cases hx : ∃ X : V F L, A*X.val=T
  · obtain ⟨X,hX⟩ := hx
    rw [sum_eq_single_of_mem X (mem_univ _)]
    · apply le_trans (b := ∑ _a ∈ solutions N C.val X.val, (1:ℝ))
      · refine sum_le_sum fun a ha => ?_
        simp only [f,hX,true_and,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
        apply Nat.cast_le_one.mpr
        apply card_le_one.mpr
        intro u hu v hv
        apply eq_of_mod hn
        simpa using dvd_sub (mem_filter.mp hv).2 (mem_filter.mp hu).2
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr (to_zero N C.val X.val)
    intro Y hy hne
    have he : A*Y.val ≠ T := fun hY => hne (Subtype.ext (mul_left_cancel₀ hA0 (hY.trans hX.symm)))
    simp only [f,he,false_and,ite_false,sum_const_zero]
  · push Not at hx
    simp only [f,hx,false_and,ite_false,sum_const_zero]
    positivity

lemma exceptional_sum (hn : N.Monic) (ht : h ≠ 0) (bud : Budget F n e B)
    (hb : k+h.natDegree ≤ 20*n) (hd : N.natDegree ≤ 20*n) (L : ℕ) :
    (∑ C : M F k, ∑ X : V F L, ∑ a ∈ solutions N C.val X.val, ∑ u ∈ solutions N a.val h,
      if exceptional N X.val (C.val*h) u.val then (1:ℝ) else 0) ≤
      (B:ℝ)^2 * (Fintype.card F:ℝ)^k := by
  apply le_trans (b := (B:ℝ)*∑ C : M F k, ((solutions N C.val 0).card:ℝ))
  · rw [mul_sum]
    refine sum_le_sum fun C _ => ?_
    have ht' := mul_ne_zero C.property.1.ne_zero ht
    apply (exceptional_count hn ht' L).trans
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bud.loss _ ht'
      (natDegree_mul_le.trans (by rw [C.property.2];exact hb)))) (by positivity)
  rw [sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (homogeneous hn k).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bud.loss _ hn.ne_zero hd)) (by positivity))

lemma volume (hn : N.Monic) (bud : Budget F n e B)
    (hd : N.natDegree ≤ 20*n) (hL : N.natDegree ≤ L) (h : F[X]) (k : ℕ) :
    (∑ C : M F k, ∑ X : V F L, ∑ a ∈ solutions N C.val X.val, ∑ _u ∈ solutions N a.val h,
      (1:ℝ)) ≤ B * (Fintype.card F:ℝ)^(k+L) := by
  apply le_trans (b := ∑ _C : M F k, (Fintype.card F:ℝ)^(L-N.natDegree) *
    (B * (Fintype.card F:ℝ)^N.natDegree))
  · refine sum_le_sum fun C _ => ?_
    apply (diag_majorize hn C.val h L (fun _ => 1) (fun _ => zero_le_one)).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [mul_one]
    exact (solution_total hn h).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bud.loss _ hn.ne_zero hd)) (by positivity))
  rw [sum_const,card_univ,card_M,nsmul_eq_mul,Nat.cast_pow,pow_add,
    mul_left_comm ((Fintype.card F:ℝ)^(L-N.natDegree)),← pow_add,Nat.sub_add_cancel hL]
  exact le_of_eq (by ring)

end DswBreach.Overlap
end
end

/- SharedEnergy -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Overlap
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open FruitG1.CommonEnergy ShortProduct
variable {j L : ℕ} {P R : M F z} {N A a u x : F[X]} {C : M F k} {S : Finset (M F z)}


lemma single_average (hn : N.Monic) (hp : sealedAt j h P.val) (hk : k < j)
    (hψ : ψ ≠ 1) (hH : 0 < H) (hz : H < z) (hv : z+N.natDegree ≤ L+H)
    (hL : H ≤ L) (bud : Budget F n e B) (ht : L+z+N.natDegree ≤ 20*n) :
    (∑ C : M F k, diag ψ H L P.val N C.val h) ≤
      B*(1+(B:ℝ)) * (Fintype.card F:ℝ)^(k+L+H) := by
  let A := P.val*N
  have hA : A.Monic := P.property.1.mul hn
  have hd : A.natDegree = z+N.natDegree := by
    unfold A
    rw [P.property.1.natDegree_mul hn,P.property.2]
  have hc (C : M F k) : ¬ A ∣ C.val*h := by
    intro hc
    have h₁ := ((small_unit hp hk C).symm.mul_right hp.1).dvd_of_dvd_mul_left
      (show P.val ∣ (C.val*h)*1 by rw [mul_one];exact (dvd_mul_right _ _).trans hc)
    have h₂ := Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one h₁)
    rw [P.property.2] at h₂
    omega
  let d := z+N.natDegree-H
  have hb : lossAt F (L+d) B := fun T hT ha => bud.loss T hT (by dsimp [d] at ha; omega)
  simp_rw [fun C : M F k => diag_eq P.property.1 hn (small_unit hp hk C) hp.1 ψ H L]
  apply (average hA hc hb hH (by dsimp [d]; omega) hψ hL (by dsimp [d]; omega)).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (bud.loss A hA.ne_zero (by omega))) (by positivity)) (by positivity)

lemma diag_sum (hn : N.Monic) (hS : ∀ P ∈ S, sealedAt j h P.val) (hk : k < j)
    (hψ : ψ ≠ 1) (hH : 0 < H) (hz : H < z) (hv : z+N.natDegree ≤ L+H)
    (hL : H ≤ L) (bud : Budget F n e B) (ht : L+z+N.natDegree ≤ 20*n) :
    (∑ C : M F k, ∑ X : V F L, ∑ a ∈ solutions N C.val X.val, ∑ u ∈ solutions N a.val h,
      ∑ P ∈ S, height ψ H N C.val X.val h a.val u.val P ^ 2) ≤
      (Fintype.card F:ℝ)^z * (B*(1+(B:ℝ)) * (Fintype.card F:ℝ)^(k+L+H)) := by
  simp_rw [sum_comm (t := S)]
  apply (sum_le_sum fun P hp =>
    single_average hn (hS _ hp) hk hψ hH hz hv hL bud ht).trans
  rw [sum_const,nsmul_eq_mul]
  have hc := card_le_univ S
  rw [card_M] at hc
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

def closePart (ψ : AddChar F ℂ) (H L : ℕ) (S : Finset (M F z)) (N c h : F[X]) : ℝ :=
  ∑ X : V F L, ∑ a ∈ solutions N c X.val, ∑ u ∈ solutions N a.val h,
    shared S (fun P R => height ψ H N c X.val h a.val u.val P *
      height ψ H N c X.val h a.val u.val R)

def overhead (B : ℕ) : ℝ := 3*(B:ℝ)^2+8*(B:ℝ)^2*(1+B)

lemma collect {q D E V Z : ℝ} (hq : 1 ≤ q) (hl : z+H ≤ L)
    (hv : V ≤ B*q^(k+L)) (hd : D ≤ q^z*(B*(1+(B:ℝ))*q^(k+L+H))) (he : E ≤ B^2*q^k)
    (ht : Z ≤ B*q^(z+H)*V+8*B*D+2*q^(2*z+2*H)*E) :
    Z ≤ overhead B * q^(k+(z+L+H)) := by
  have hq' : 0 < q := by linarith
  have hehe : q^(2*z+2*H)*q^k ≤ q^(k+(z+L+H)) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hq (by omega)
  calc
    _ ≤ B*q^(z+H)*(B*q^(k+L))+8*B*(q^z*(B*(1+(B:ℝ))*q^(k+L+H))) +
          2*q^(2*z+2*H)*(B^2*q^k) := by
      exact ht.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hv (by positivity))
        (mul_le_mul_of_nonneg_left hd (by positivity))) (mul_le_mul_of_nonneg_left he (by positivity)))
    _ ≤ _ := by
      have hu := mul_le_mul_of_nonneg_left hehe (by positivity : 0 ≤ 2*(B:ℝ)^2)
      unfold overhead
      simp only [pow_add] at hu ⊢
      linarith only [hu]


def aggregate (N h : F[X]) (f : M F k → V F L → V F N.natDegree → V F N.natDegree → ℝ) : ℝ :=
  ∑ C : M F k, ∑ X : V F L, ∑ a ∈ solutions N C.val X.val, ∑ u ∈ solutions N a.val h, f C X a u

lemma aggregate_bound {f g l : M F k → V F L → V F N.natDegree → V F N.natDegree → ℝ}
    {α β γ : ℝ} (H : ∀ C X a u, a ∈ solutions N C.val X.val →
      f C X a u ≤ α + β*g C X a u + γ*l C X a u) :
    aggregate N h f ≤ α*aggregate (k := k) (L := L) N h (fun _ _ _ _ => 1) +
      β*aggregate N h g + γ*aggregate N h l := by
  simp only [aggregate,mul_sum,← sum_add_distrib,mul_one]
  exact sum_le_sum fun C _ => sum_le_sum fun X _ => sum_le_sum fun a ha =>
    sum_le_sum fun u _ => H C X a u ha

theorem shared_energy (hn : N.Monic) (hS : ∀ P ∈ S, sealedAt j h P.val) (hk : k < j)
    (hψ : ψ ≠ 1) (hH : 0 < H) (hz : H < z) (hv : z+N.natDegree ≤ L+H)
    (hL : z+H ≤ L) (hje : z ≤ j+H) (bud : Budget F n e B)
    (ht : L+z+N.natDegree ≤ 20*n) (hb : k+h.natDegree ≤ 20*n) (hh : h ≠ 0) :
    (∑ C : M F k, closePart ψ H L S N C.val h) ≤
      overhead B * (Fintype.card F:ℝ)^(k+(z+L+H)) := by
  refine collect (Nat.one_le_cast.mpr Fintype.card_pos) hL (volume hn bud (by omega)
    (by omega : N.natDegree ≤ L) h k) (diag_sum hn hS hk hψ hH hz hv (by omega) bud ht)
    (exceptional_sum hn hh bud hb (by omega) L) ?_
  refine aggregate_bound (N := N) (h := h) (k := k) (L := L)
    (f := fun C X a u => shared S (fun P R => height ψ H N C.val X.val h a.val u.val P *
      height ψ H N C.val X.val h a.val u.val R))
    (g := fun C X a u => ∑ P ∈ S, height ψ H N C.val X.val h a.val u.val P ^ 2)
    (l := fun C X _ u => if exceptional N X.val (C.val*h) u.val then 1 else 0)
    (α := B*(Fintype.card F:ℝ)^(z+H)) (β := 8*B) (γ := 2*(Fintype.card F:ℝ)^(2*z+2*H)) ?_
  intro C X a u ha
  have hl : X.val.natDegree ≤ L := by
    by_cases h0 : X.val = 0
    · simp [h0]
    have hl := mem_degreeLT.mp X.property
    rw [degree_eq_natDegree h0,Nat.cast_lt] at hl
    exact hl.le
  exact shared_bound hn hS hk hψ hH (d := z+N.natDegree-H) (by omega) hje
    (mem_filter.mp ha).2 bud (by omega) hb (by omega) hh u.val

end DswBreach.Overlap
end
end

/- Divided -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Overlap
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open FruitG1.CommonEnergy ShortProduct
variable {j L : ℕ} {P R : M F z} {N A a u x : F[X]} {C : M F k} {S : Finset (M F z)}

open FruitG1.SharpWeight FruitG1.LeftGram
variable {G : F[X]}


def multiples (G : F[X]) (H : ℕ) :=
  (frequencies F H).filter fun t => G ∣ t.val

lemma multiples_card (hg : G ≠ 0) (hj : j ≤ G.natDegree) (H : ℕ) :
    (Fintype.card F:ℝ)^j * ((multiples G H).card:ℝ) ≤ (Fintype.card F:ℝ)^H := by
  by_cases h : H ≤ G.natDegree
  · have he : multiples G H = ∅ := by
      refine eq_empty_of_forall_notMem fun t ht => ?_
      obtain ⟨ht,hd⟩ := mem_filter.mp ht
      exact (mem_filter.mp ht).2 (short_zero_of_dvd hg rfl (LT_mono h t.property) hd)
    rw [he,card_empty,Nat.cast_zero,mul_zero]
    positivity
  have hc : (multiples G H).card ≤ Fintype.card F^(H-G.natDegree) := by
    apply le_trans _ (card_V_dvd_sub_le hg 0 H)
    apply card_le_card
    intro t ht
    exact mem_filter.mpr ⟨mem_univ _,by simpa using (mem_filter.mp ht).2⟩
  have hu : Fintype.card F^j * (multiples G H).card ≤ Fintype.card F^H := by
    apply le_trans (Nat.mul_le_mul_left _ hc)
    rw [← pow_add]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  exact_mod_cast hu

def restricted (P R G : F[X]) (H : ℕ) :=
  (core F H).filter fun t => G ∣ det P R t

lemma restricted_card (hg : G ≠ 0) (hj : j ≤ G.natDegree)
    (hc : IsCoprime P.val R.val) (hd : G ∣ P.val ∨ G ∣ R.val) (H : ℕ) :
    (Fintype.card F:ℝ)^j * ((restricted P.val R.val G H).card:ℝ) ≤
      (Fintype.card F:ℝ)^(2*H) := by
  have hcar : (restricted P.val R.val G H).card ≤
      (multiples G H).card * (frequencies F H).card := by
    rcases hd with hp|hr
    · rw [← card_product]
      refine card_le_card fun t ht => ?_
      obtain ⟨ht,hd⟩ := mem_filter.mp ht
      obtain ⟨h1,h2⟩ := mem_product.mp ht
      refine mem_product.mpr ⟨mem_filter.mpr ⟨h1,?_⟩,h2⟩
      apply (hc.of_isCoprime_of_dvd_left hp).dvd_of_dvd_mul_right
      simpa [det,delta] using dvd_add hd (dvd_mul_of_dvd_right hp t.2.val)
    rw [mul_comm,← card_product]
    refine card_le_card fun t ht => ?_
    obtain ⟨ht,hd⟩ := mem_filter.mp ht
    obtain ⟨h1,h2⟩ := mem_product.mp ht
    refine mem_product.mpr ⟨h1,mem_filter.mpr ⟨h2,?_⟩⟩
    apply (hc.symm.of_isCoprime_of_dvd_left hr).dvd_of_dvd_mul_right
    simpa [det,delta] using dvd_sub (dvd_mul_of_dvd_right hr t.1.val) hd
  rw [two_mul,pow_add]
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcar) (by positivity : 0 ≤
    (Fintype.card F:ℝ)^j)).trans
  rw [Nat.cast_mul,← mul_assoc]
  exact mul_le_mul (multiples_card hg hj H)
    (by exact_mod_cast ((card_le_univ (frequencies F H)).trans_eq (card_V F H)))
    (by positivity) (by positivity)

def contains (G : F[X]) (r : ℕ) := univ.filter fun D : M F r => G ∣ D.val

lemma restrict_weight (hD : D ∈ contains G r) (ψ : AddChar F ℂ) (P R : F[X])
    (H b : ℕ) (y : Fin f → F) :
    weight ψ P R D.val H b f y =
      band ψ P R D.val (b-r) (restricted P R G H) y := by
  rw [weight_eq,D.property.2]
  unfold band FruitG1.SharpWeight.packet
  have he : (core F H).filter (fun t => D.val ∣ det P R t) =
      (restricted P R G H).filter (fun t => D.val ∣ det P R t) := by
    ext t
    simp only [restricted,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,(mem_filter.mp hD).2.trans h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [he]

lemma restricted_mass (hg : G ≠ 0) (hj : j ≤ G.natDegree)
    (hd : G ∣ P.val ∨ G ∣ R.val) (budget : lossAt F (20*n) B) (hψ : ψ ≠ 1)
    (hc : IsCoprime P.val R.val) (hz : H ≤ z) (hn : z ≤ n) (hb : b ≤ n)
    (hr : r ≤ b) (hf : f+2*r+1 = z+H+b) :
    (Fintype.card F:ℝ)^j *
      (∑ D ∈ contains G r, ∑ y, ‖weight ψ P.val R.val D.val H b f y‖ ^ 2) ≤
      (B:ℝ)^2 * (Fintype.card F:ℝ)^(f+2*H+b-r+1) := by
  let T := restricted P.val R.val G H
  have h := band_mass (r := r) (m := b-r) (f := f) budget hψ hc hz hn
    (by omega) (by omega) (T := T) (fun _ hx => core_ne (mem_filter.mp hx).1)
  apply le_trans (b := (Fintype.card F:ℝ)^j * ∑ D : M F r, ∑ y : Fin f → F,
    ‖band ψ P.val R.val D.val (b-r) T y‖^2)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (b := ∑ D ∈ contains G r, ∑ y : Fin f → F,
      ‖band ψ P.val R.val D.val (b-r) T y‖^2)
    · refine sum_le_sum fun D hD => sum_le_sum fun y _ => ?_
      rw [restrict_weight hD]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun D _ _ => sum_nonneg fun y _ => sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (Fintype.card F:ℝ)^j)).trans
  rw [← mul_assoc,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (restricted_card hg hj hc hd H) (by positivity)) (by positivity)).trans_eq
  rw [show f+2*H+b-r+1 = 2*H+(f+(b-r)+1) by omega,pow_add _ (2*H)]
  ring

end DswBreach.Overlap
end
end

/- DividedCorrection -/
section
noncomputable section
open Polynomial Finset BreachPort BreachPort.CGU
open scoped Classical ComplexConjugate
namespace DswBreach.Overlap
open OddTwin OddTwin.Char3ReflectionEngine OddTwin.Char3Prop26Closure
open OddTwin.Char3Prop26Final
open FruitG1.Dispersion FruitG1.Collapse FruitG1.Cusp FruitG1.Selberg
open DswBreach.Flags
variable {F : Type} [Field F] [Fintype F] {n z H b f r s d k Y V₀ c B K M₀ : ℕ}
variable {p : M F z × M F z} {D : M F r} {J : M F s} {h W I : F[X]} {ψ : AddChar F ℂ} {e : ℝ}

open FruitG1.CommonEnergy ShortProduct
variable {j L : ℕ} {P R : M F z} {N A a u x : F[X]} {C : M F k} {S : Finset (M F z)}

open FruitG1.SharpWeight FruitG1.LeftGram
variable {G : F[X]}

lemma pow_band {q B : ℝ} (hq : 1 ≤ q) (hz : H ≤ z) (hb : b+j ≤ 2*z) (hr : r ≤ b) (f : ℕ) :
    (q^H/q^z)^2*(q^(z+H)*B^2*q^(f+(b-r)+1)+q^(j+(r+f+2*(b-r)))) ≤
      (B^2+1)*q^(f+2*H+b-r+1) := by
  have hq' := zero_lt_one.trans_le hq
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_add,add_mul,one_mul,add_mul]
  simp only [← pow_mul,← pow_add]
  rw [mul_comm (q^(z+H)),mul_assoc (B^2),mul_left_comm _ (B^2),← pow_add,← pow_add,mul_assoc,
    ← pow_add]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by omega)) (by positivity))
    (pow_le_pow_right₀ hq (by omega))


lemma restrict_correction (hD : D ∈ contains G r) (ψ : AddChar F ℂ)
    (z H b : ℕ) (y : Fin f → F) :
    correction ψ D.val z H b f y =
    ((Fintype.card F:ℂ)^H / (Fintype.card F:ℂ)^z) *
      (Low.band ψ D.val (b-r) (multiples G (z+H)) y + ((frequencies F (b-r)).card:ℂ)) := by
  rw [Low.correction_eq]
  unfold Low.band Low.packet
  have he : (frequencies F (z+H)).filter (fun t => D.val ∣ t.val) =
      (multiples G (z+H)).filter (fun t => D.val ∣ t.val) := by
    ext t
    simp only [multiples,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,(mem_filter.mp hD).2.trans h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [he]

theorem correction_mass (hg : G ≠ 0) (hj : j ≤ G.natDegree)
    (hk : lossAt F n B) (hψ : ψ ≠ 1) (hz : H ≤ z) (hb : b+j ≤ 2*z)
    (hr : r ≤ b) (hf : f+2*r+1 = z+H+b) (hn : z+H ≤ n) (hfn : f ≤ n) :
    (Fintype.card F:ℝ)^j * (∑ D ∈ contains G r, ∑ y : Fin f → F,
      ‖correction ψ D.val z H b f y‖^2) ≤
      2*((B:ℝ)^2+1)*(Fintype.card F:ℝ)^(f+2*H+b-r+1) := by
  let q : ℝ := Fintype.card F
  have hq : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  have hq₀ := zero_le_one.trans hq
  let w := fun (D : M F r) (y : Fin f → F) =>
    Low.band ψ D.val (b-r) (multiples G (z+H)) y
  let c : ℂ := (frequencies F (b-r)).card
  have hpart (D : M F r) (hD : D ∈ contains G r) (y : Fin f → F) :
      ‖correction ψ D.val z H b f y‖^2 ≤
        2*((q^H/q^z)^2*(‖w D y‖^2 + ‖c‖^2)) := by
    rw [restrict_correction hD,norm_mul,mul_pow,norm_div,norm_pow,norm_pow,Complex.norm_natCast,
      mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans add_sq_le) (sq_nonneg _)
  have hm := Low.band_mass (r := r) (m := b-r) hk hψ hn (by omega : f+r+1 = z+H+(b-r)) hfn
    (T := multiples G (z+H)) (fun _ hx hh =>
      (mem_filter.mp (mem_filter.mp hx).1).2 (by rw [hh];rfl))
  apply le_trans (b := q^j * ∑ D : M F r, ∑ y : Fin f → F, 2*((q^H/q^z)^2*(‖w D y‖^2 + ‖c‖^2)))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (sum_le_sum fun D hD => sum_le_sum fun y _ => hpart D hD y).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => sum_nonneg fun _ _ => by positivity))
  simp only [← mul_sum,sum_add_distrib]
  rw [mul_assoc (2:ℝ) ((B:ℝ)^2+1),mul_left_comm (q^j) 2,mul_left_comm (q^j),mul_add (q^j)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (pow_band hq hz hb hr f)
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (sq_nonneg _)
  · apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ q^j)).trans
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (multiples_card hg hj _) (by positivity)) (by positivity)
  rw [pow_add _ j]
  exact mul_le_mul_of_nonneg_left (zero_pair F r f (b-r)) (by positivity)

theorem effective_mass (hg : G ≠ 0) (hj : j ≤ G.natDegree)
    (hd : G ∣ P.val ∨ G ∣ R.val) (hk : lossAt F (20*n) B) (hψ : ψ ≠ 1)
    (hc : IsCoprime P.val R.val) (hz : H ≤ z) (hn : z ≤ n) (hb : b ≤ n)
    (hr : r ≤ b) (hf : f+2*r+1 = z+H+b) (hb' : b+j ≤ 2*z) :
    (Fintype.card F:ℝ)^j * (∑ D ∈ contains G r, ∑ y,
      ‖effective ψ P.val R.val D.val z H b f y‖^2) ≤
      Low.lowCoeff B*(Fintype.card F:ℝ)^(f+2*H+b-r+1) := by
  have hpart (D : M F r) (y : Fin f → F) :
      ‖effective ψ P.val R.val D.val z H b f y‖^2 ≤
        2*(‖weight ψ P.val R.val D.val H b f y‖^2 + ‖correction ψ D.val z H b f y‖^2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans add_sq_le
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun D (_ : D ∈ contains G r) =>
    sum_le_sum fun y _ => hpart D y) (by positivity : 0 ≤ (Fintype.card F:ℝ)^j)).trans
  simp only [← mul_sum,sum_add_distrib]
  rw [Low.lowCoeff,mul_assoc,add_mul,mul_left_comm _ (2:ℝ),mul_add]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (restricted_mass hg hj hd hk hψ hc hz hn hb hr hf)
    (correction_mass hg hj hk hψ hz hb' hr hf (by omega) (by omega))) (by norm_num)

end DswBreach.Overlap
end
end
