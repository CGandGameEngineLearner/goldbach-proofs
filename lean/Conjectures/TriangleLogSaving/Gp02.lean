import Mathlib
import Conjectures.TriangleLogSaving.Gc07

namespace NightEnergy
def valid (n x : ℕ) := 2*x < n ∧ (n-x).Prime ∧ n < x.minFac^3
def shift (C : Finset ℕ) (a : ℤ) : Finset ℤ := C.image fun x : ℕ => (x:ℤ)+a

theorem exclude {n x y : ℕ} (h : valid n x) (hy : 4*y < n) (hy' : y^3 ≤ n)
    (p : ℕ) (hp : p ∈ y.primesLE) :
    (¬ (p:ℤ) ∣ (x:ℤ)) ∧ (¬ (p:ℤ) ∣ (x:ℤ)-(n:ℤ)) := by
  obtain ⟨hu,hx,hm⟩ := h
  obtain ⟨hle,pr⟩ := Nat.mem_primesLE.mp hp
  constructor
  · intro e
    have le := Nat.minFac_le_of_dvd pr.two_le (Int.natCast_dvd_natCast.mp e)
    exact hm.not_ge ((Nat.pow_le_pow_left (le.trans hle) 3).trans hy')
  · intro e
    have eq : p = n-x := (Nat.prime_dvd_prime_iff_eq pr hx).mp
      (Int.natCast_dvd_natCast.mp (by rw [Int.ofNat_sub (by omega),← neg_sub];exact dvd_neg.mpr e))
    omega

theorem four {n y : ℕ} {C D : Finset ℕ} (hc : ∀ i ∈ C, valid n i)
    (hd : ∀ i ∈ D, valid n i) (hy : 4*y < n) (hy' : y^3 ≤ n)
    (a b : ℤ) (hab : a ≠ b) (h : (shift C a ∩ shift D b).Nonempty) :
    ∃ (A : Finset ℤ) (T : Finset ℕ), A.card = 4 ∧
      (∀ i ∈ A, |i| ≤ 2*(n:ℤ)) ∧ (shift C a ∩ shift D b).card ≤ T.card ∧
      (∀ x ∈ T, x ≤ n ∧ ∀ i ∈ A, ∀ p ∈ y.primesLE, ¬ (p:ℤ) ∣ (x:ℤ)+i) := by
  let d := a-b
  let T := C.filter fun x : ℕ => (x:ℤ)+a ∈ shift D b
  have le : (shift C a ∩ shift D b) ⊆ shift T a := by
    intro j hj
    obtain ⟨m,o⟩ := Finset.mem_inter.mp hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp m
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,o⟩,rfl⟩
  have aux (x) (hx : x ∈ T) : valid n x ∧ ∃ z, valid n z ∧ (x:ℤ)+d = z := by
    obtain ⟨m,o⟩ := Finset.mem_filter.mp hx
    obtain ⟨z,hz,e⟩ := Finset.mem_image.mp o
    exact ⟨hc _ m,z,hd _ hz,by unfold d;omega⟩
  obtain ⟨x,hx⟩ := h.mono le
  obtain ⟨i,hi,_⟩ := Finset.mem_image.mp hx
  obtain ⟨⟨hi',_⟩,z,⟨hz,_⟩,e⟩ := aux i hi
  have nd : d ≠ 0 := sub_ne_zero.mpr hab
  refine ⟨{0,-(n:ℤ),d,d-n},T,?_,?_,(Finset.card_le_card le).trans Finset.card_image_le,?_⟩
  · rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
      Finset.card_singleton] <;> simp only [Finset.mem_insert,Finset.mem_singleton] <;> omega
  · intro j hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    exact abs_le.mpr ⟨by omega,by omega⟩
  intro j hj
  obtain ⟨m,t,o,r⟩ := aux j hj
  refine ⟨by have := m.1;omega,?_⟩
  intro k hk p hp
  have h1 := exclude m hy hy' p hp
  have h2 := exclude o hy hy' p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl
  · simpa using h1.1
  · exact h1.2
  · rw [r]; exact h2.1
  rw [← add_sub_assoc,r]
  exact h2.2

theorem sift (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ C D : Finset ℕ, (∀ x ∈ C, valid n x) → (∀ x ∈ D, valid n x) →
    ∀ a b : ℤ, a ≠ b →
      ((shift C a ∩ shift D b).card:ℝ) ≤ (n:ℝ) / (Real.log n)^((4:ℝ)-δ) := by
  obtain ⟨K,hK,N,hN⟩ := SiftGU.tupleSieve
  have lim : Filter.Tendsto (fun n : ℕ => Real.log (n:ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (DualSieve319.log_negligible (4-δ) (1/2) (1/2) (by norm_num) (by norm_num))
  have h2 := lim.eventually (DualSieve319.main_negligible 4 δ (128*K) hδ (by positivity))
  filter_upwards [Filter.eventually_ge_atTop N,Filter.eventually_ge_atTop 1024,
    lim.eventually_gt_atTop 1,h1,h2,
    (Real.tendsto_sqrt_atTop.comp lim).eventually_ge_atTop 128] with n hn hn' hl h3 h4 hs
  intro C D hc hd a b hab
  change 1 < Real.log n at hl
  change 128 ≤ Real.sqrt (Real.log n) at hs
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hl0 : 0 < Real.log n := by linarith
  let y := DualSieve319.fast 4 n
  obtain ⟨hslow,hfast,hy⟩ := DualSieve319.cuts_info (r := 4) (by decide) hn' (by norm_num; linarith)
  have hY : (y:ℝ) ≤ Real.exp (Real.log n / (32*(↑(4:ℕ):ℝ))) := Nat.floor_le (Real.exp_pos _).le
  have hy' : y^3 ≤ n := by
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg y) hY 3
    rw [← Real.exp_nat_mul] at hh
    have le : ((y:ℝ)^3) ≤ n := hh.trans ((Real.exp_le_exp.mpr (show
      ((3:ℕ):ℝ)*(Real.log n / (32*(↑(4:ℕ):ℝ))) ≤ Real.log n by push_cast;linarith)).trans_eq (Real.exp_log hn0))
    exact_mod_cast le
  rcases (shift C a ∩ shift D b).eq_empty_or_nonempty with h|h
  · rw [h,Finset.card_empty,Nat.cast_zero]; positivity
  obtain ⟨A,T,ha,hb,le,ht⟩ := four hc hd hy hy' a b hab h
  have hb' := hN n hn A (Finset.card_pos.mp (by omega)) (by rw [ha];push_cast;linarith)
    hb y (hslow.trans hfast) T ht
  rw [ha] at hb'
  have he := DualSieve319.error_arith (r:=4) (by decide) hn0 (Nat.cast_nonneg y) hY h3
  have hylog : Real.log n / 128 ≤ Real.log ((y:ℝ)+1) := by
    unfold y DualSieve319.fast
    norm_num
    exact DualSieve319.log_floor _
  have hm := DualSieve319.main_arith (k:=4) (l:=0) (ε:=δ) hn0 hl (by norm_num : (1:ℝ) ≤ 128)
    hK hylog (le_refl (Real.sqrt (Real.log n))) h4
  norm_num at hm he
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_trans (mul_le_mul_of_nonneg_right ((show ((shift C a ∩ shift D b).card:ℝ) ≤ T.card by
    exact_mod_cast le).trans hb') (by positivity))
  rw [add_mul]
  exact (add_le_add hm he).trans_eq (by ring)

theorem gram {ι : Type} [DecidableEq ι] (I : Finset ι) (U : Finset ℤ)
    (S : ι → Finset ℤ) (a : ι → ℝ) (K : ℝ) (hk : 0 ≤ K)
    (sub : ∀ i ∈ I, S i ⊆ U)
    (overlap : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ((S i ∩ S j).card:ℝ) ≤ K) :
    |(∑ z ∈ U, (∑ i ∈ I, if z ∈ S i then a i else 0)^2) -
      ∑ i ∈ I, (S i).card * (a i)^2| ≤ K * I.card * ∑ i ∈ I, (a i)^2 := by
  let b := fun i z => if z ∈ S i then a i else 0
  let d := fun i j => ((S i ∩ S j).card:ℝ) * a i * a j
  have entry (i) (hi : i ∈ I) (j) :
      (∑ z ∈ U, b i z * b j z) = d i j := by
    calc
      _ = ∑ z ∈ U, if z ∈ S i ∩ S j then a i * a j else 0 := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases h : z ∈ S i <;> by_cases g : z ∈ S j <;> simp [b,h,g]
      _ = _ := by
        rw [Finset.sum_ite_mem,Finset.inter_eq_right.mpr (Finset.inter_subset_left.trans (sub i hi)),
          Finset.sum_const,nsmul_eq_mul]
        unfold d
        ring
  have e : (∑ z ∈ U, (∑ i ∈ I, b i z)^2) = ∑ i ∈ I, ∑ j ∈ I, d i j := by
    simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by simpa only [mul_comm (b i _) (b j _)] using entry i hi j
  have diag : (∑ i ∈ I, (S i).card * (a i)^2) =
      ∑ i ∈ I, ∑ j ∈ I, if i = j then d i j else 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [hi,d,pow_two,mul_assoc]
  have h (i) (hi : i ∈ I) (j) (hj : j ∈ I) :
      |d i j - (if i = j then d i j else 0)| ≤ K*((a i)^2+(a j)^2)/2 := by
    split
    · rw [sub_self,abs_zero]; positivity
    rename_i ne
    unfold d
    rw [sub_zero,mul_assoc,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (S i ∩ S j).card)]
    have ha : |a i * a j| ≤ ((a i)^2+(a j)^2)/2 := by
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (a i+a j)],by nlinarith [sq_nonneg (a i-a j)]⟩
    rw [mul_div_assoc]
    exact mul_le_mul (overlap i hi j hj ne) ha (abs_nonneg _) hk
  change |(∑ z ∈ U, (∑ i ∈ I, b i z)^2) - _| ≤ _
  rw [e,diag,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, K*((a i)^2+(a j)^2)/2 := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (h i hi))
    _ = _ := by
      simp only [← Finset.sum_div,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
        nsmul_eq_mul]
      ring

def carrier (C : Finset ℕ) (f : ℤ →₀ ℝ) :=
  (C.image fun i : ℕ => (i:ℤ)).biUnion fun x => f.support.image fun t => x+t

theorem sub (C : Finset ℕ) (f : ℤ →₀ ℝ) (t) (ht : t ∈ f.support) :
    shift C t ⊆ carrier C f := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem _ hy,Finset.mem_image_of_mem _ ht⟩

theorem translate (C : Finset ℕ) (f : ℤ →₀ ℝ) (z : ℤ) :
    (∑ t ∈ f.support, if z ∈ shift C t then f t else 0) = ∑ j ∈ C, f (z-(j:ℤ)) := by
  have aux (t : ℤ) : (if z ∈ shift C t then f t else 0) =
      ∑ j ∈ C, if t = z-(j:ℤ) then f t else 0 := by
    by_cases h : z ∈ shift C t
    · rw [if_pos h]
      obtain ⟨i,hi,e⟩ := Finset.mem_image.mp h
      rw [Finset.sum_eq_single_of_mem i hi]
      · simp [show t = z-(i:ℤ) by omega]
      intro j _ hj
      exact ite_eq_right (fun he => (hj (by omega)).elim)
    rw [ite_eq_right (fun a => (h a).elim)]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    exact ite_eq_right (fun e => (h (Finset.mem_image.mpr ⟨j,hj,by omega⟩)).elim)
  simp_rw [aux]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_ite_eq']
  split
  · rfl
  rename_i h
  exact (not_ne_iff.mp (mt Finsupp.mem_support_iff.mpr h)).symm

theorem size (C : Finset ℕ) (t : ℤ) : (shift C t).card = C.card := by
  exact Finset.card_image_of_injective _ (by intro a b h; dsimp at h; omega)

theorem cross {C D : Finset ℕ} (h : Disjoint C D) {K : ℝ} (hk : 0 ≤ K)
    (a b : ℤ) (hab : a ≠ b → ((shift C a ∩ shift D b).card:ℝ) ≤ K) :
    ((shift C a ∩ shift D b).card:ℝ) ≤ K := by
  by_cases e : a = b
  · subst b
    have d : Disjoint (shift C a) (shift D a) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j,hj,e⟩ := Finset.mem_image.mp hy
      exact Finset.disjoint_left.mp h hi ((show j=i by omega) ▸ hj)
    simpa [Finset.disjoint_iff_inter_eq_empty.mp d] using hk
  exact hab e

theorem full {C D : Finset ℕ} (f g : ℤ →₀ ℝ) (h : Disjoint C D) {K : ℝ} (hk : 0 ≤ K)
    (hcd : ∀ P Q : Finset ℕ, P ⊆ C ∪ D → Q ⊆ C ∪ D → ∀ a b : ℤ, a ≠ b →
      ((shift P a ∩ shift Q b).card:ℝ) ≤ K) :
    let en := fun t : ℤ →₀ ℝ => ∑ i ∈ t.support, t i ^ 2
    |(∑ z ∈ carrier C f ∪ carrier D g,
      ((∑ i ∈ C, f (z-(i:ℤ))) + (∑ i ∈ D, g (z-(i:ℤ))))^2) -
      ((C.card:ℝ)*en f + (D.card:ℝ)*en g)| ≤
      K * ((f.support.card:ℝ)+g.support.card) * (en f + en g) := by
  classical
  intro en
  let I := f.support.disjSum g.support
  let U := carrier C f ∪ carrier D g
  let S : ℤ ⊕ ℤ → Finset ℤ := Sum.elim (shift C) (shift D)
  let a : ℤ ⊕ ℤ → ℝ := Sum.elim f g
  have hu : ∀ i ∈ I, S i ⊆ U := by
    intro i hi
    rcases Finset.mem_disjSum.mp hi with ⟨i,hm,rfl⟩|⟨i,hm,rfl⟩
    · exact (sub C f i hm).trans Finset.subset_union_left
    exact (sub D g i hm).trans Finset.subset_union_right
  have ho : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ((S i ∩ S j).card:ℝ) ≤ K := by
    rintro (i|i) _ (j|j) _ he
    · exact hcd C C Finset.subset_union_left Finset.subset_union_left i j (fun e => he (congrArg _ e))
    · exact cross h hk i j (hcd C D Finset.subset_union_left Finset.subset_union_right i j)
    · exact cross h.symm hk i j (hcd D C Finset.subset_union_right Finset.subset_union_left i j)
    exact hcd D D Finset.subset_union_right Finset.subset_union_right i j (fun e => he (congrArg _ e))
  have e := gram I U S a K hk hu ho
  simp only [I,U,S,a,Finset.sum_disjSum,Sum.elim_inl,Sum.elim_inr,Finset.card_disjSum,
    Nat.cast_add,size,← Finset.mul_sum] at e
  simp_rw [← translate C f,← translate D g]
  exact e

end NightEnergy


theorem Conjectures.TriangleLogSaving.Gp02 : (open scoped Classical in
∀ η : ℝ, 0 < η → η < 1 → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 1024 ≤ n → Even n →
let L := Real.log n
let Z := (n:ℝ)/L^2
let I := (Finset.Icc 1 n).filter fun x => n ≤ 4*x ∧ 2*x < n
let B := I.filter fun x => (n-x).Prime
let R := B.filter fun x => n < x.minFac^3
let liftZ := fun C : Finset ℕ => C.image (fun i => (i:ℤ))
let mul := fun (C : Finset ℕ) (f : ℤ →₀ ℝ) (z : ℤ) => ∑ j ∈ C, f (z-(j:ℤ))
∀ C D : Finset ℕ, C ⊆ R → D ⊆ R → Disjoint C D →
∀ f g : ℤ →₀ ℝ, (f.support.card:ℝ) + g.support.card ≤ L^((2:ℝ)-η) →
let H := fun (S : Finset ℕ) (h : ℤ →₀ ℝ) =>
 (liftZ S).biUnion fun x => h.support.image (fun t => x+t)
let en := fun h : ℤ →₀ ℝ => ∑ j ∈ h.support, (h j)^2
|(∑ z ∈ H C f ∪ H D g, (mul C f z + mul D g z)^2) -
 ((C.card:ℝ)*en f + (D.card:ℝ)*en g)| ≤ Z / L^(η/2) * (en f + en g)) := by
  classical
  intro η he _
  have hl : Filter.Tendsto (fun n : ℕ => Real.log (n:ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply Filter.eventually_atTop.mp
  filter_upwards [NightEnergy.sift (η/2) (by positivity),
    hl.eventually_gt_atTop 0] with n hs hL
  intro hn _ L Z I B R liftZ mul C D hc hd h f g hfg H en
  let K := (n:ℝ) / L^((4:ℝ)-η/2)
  have hl0 : 0 < L := hL
  have hk : 0 ≤ K := by unfold K; positivity
  have valid (P : Finset ℕ) (hp : P ⊆ C ∪ D) : ∀ x ∈ P, NightEnergy.valid n x := by
    intro x hx
    obtain ⟨hb,hr⟩ := Finset.mem_filter.mp ((Finset.union_subset hc hd) (hp hx))
    obtain ⟨hi,pr⟩ := Finset.mem_filter.mp hb
    exact ⟨(Finset.mem_filter.mp hi).2.2,pr,hr⟩
  have e := NightEnergy.full f g h hk (fun P Q hp hq => hs P Q (valid P hp) (valid Q hq))
  have heq (S : Finset ℕ) : liftZ S = S.image (fun i : ℕ => (i:ℤ)) := by
    ext z
    simp [liftZ]
  unfold H
  rw [heq,heq]
  apply le_trans e
  apply mul_le_mul_of_nonneg_right
  · apply (mul_le_mul_of_nonneg_left hfg hk).trans
    have hm : L^((4:ℝ)-η/2) = L^2 * L^(η/2) * L^((2:ℝ)-η) := by
      rw [← Real.rpow_two,← Real.rpow_add hl0,← Real.rpow_add hl0]
      congr 1
      ring
    unfold K Z
    rw [hm]
    apply le_of_eq
    field_simp
  · dsimp only; positivity
