import Conjectures.TriangleLogSaving.Gr05.MomentAux

/- The cost moments in MomentAux follow our GV06, GW09 and kamyururi's Gu01. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Crown
open SiftGU

private abbrev Co := ℤ × ℤ × ℤ

private def slopes : Finset Co :=
  (Icc (-2) 2 ×ˢ Icc (-2) 2 ×ˢ Icc (-2) 2).erase (0,0,0)

private def valM (N n u v : ℕ) (c : Co) : ℤ :=
  c.1 * n + c.2.1 * ((u:ℤ)-4*N) + c.2.2 * ((v:ℤ)-4*N)

private lemma repM {N n u v : ℕ} {x : ℤ} (h : x ∈ form N n u v) :
    ∃ c : Co, (c.1 ∈ Icc (-1) 1 ∧ c.2.1 ∈ Icc (-1) 1 ∧ c.2.2 ∈ Icc (-1) 1) ∧
      x = valM N n u v c := by
  simp only [form,tips,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨(0,0,0), by decide, by simp [valM]⟩
  · exact ⟨(0,1,0), by decide, by simp [valM]⟩
  · exact ⟨(0,-1,0), by decide, by simp [valM]⟩
  · exact ⟨(0,0,1), by decide, by simp [valM]⟩
  · exact ⟨(0,0,-1), by decide, by simp [valM]⟩
  · exact ⟨(-1,1,0), by decide, by simp [valM]; ring⟩
  · exact ⟨(-1,0,1), by decide, by simp [valM]; ring⟩

private lemma repDiff {N n u v : ℕ} {x y : ℤ} (hx : x ∈ form N n u v)
    (hy : y ∈ form N n u v) (hne : x ≠ y) :
    ∃ c ∈ slopes, x-y = valM N n u v c := by
  obtain ⟨⟨a,b,c⟩, hp, rfl⟩ := repM hx
  obtain ⟨⟨d,e,f⟩, hq, rfl⟩ := repM hy
  refine ⟨(a-d,b-e,c-f), mem_erase.mpr ⟨?_,?_⟩, by simp only [valM]; ring⟩
  · simp only [ne_eq, Prod.mk.injEq, sub_eq_zero]
    rintro ⟨rfl,rfl,rfl⟩
    exact hne rfl
  · simp only [mem_product,mem_Icc] at hp hq ⊢
    omega

private lemma costProdM {ι : Type} (S : Finset ι) (f : ι → ℕ) (R : ℝ)
    (hf : ∀ i ∈ S, 0 < f i) (hb : ∀ i ∈ S, cost (f i) ≤ R) (hr : 0 ≤ R) :
    cost (∏ i ∈ S, f i) ≤ R^S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [cost]
  | @insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, pow_succ']
    have hp := hf a (mem_insert_self ..)
    have h : ∀ i ∈ s, 0 < f i := fun i hi => hf i (mem_insert_of_mem hi)
    exact (cost_mul_le hp (prod_pos h)).trans
      (mul_le_mul (hb a (mem_insert_self ..))
        (ih h (fun i hi => hb i (mem_insert_of_mem hi))) (zero_le_one.trans (one_le_cost _)) hr)

private def feeM (k : ℕ) (x : ℤ) := cost x.natAbs ^ k

private lemma feePos (k : ℕ) (x : ℤ) : 0 ≤ feeM k x :=
  pow_nonneg (zero_le_one.trans (one_le_cost _)) _

private lemma pointM {N n u v : ℕ} (hN : 0 < N) (hn : n ∈ targ N) (hu : u ∈ off N)
    (hv : v ∈ off N) (g : good N u v) :
    W N n u v ^ 3 ≤ ∑ c ∈ slopes, feeM (7*7*7*3) (valM N n u v c) := by
  let R := fun c => cost (valM N n u v c).natAbs
  have hne : slopes.Nonempty := ⟨(1,0,0), mem_erase.mpr ⟨by decide, by simp⟩⟩
  obtain ⟨c,hc,hmax⟩ := exists_max_image slopes R hne
  have hrc : 1 ≤ R c := one_le_cost _
  have hr := zero_le_one.trans hrc
  have h7 : (form N n u v).card = 7 := by
    obtain ⟨h,h'⟩ := seven hN hn hu hv g
    rw [form,card_insert_of_notMem h',h]
  have H : cost (discr (form N n u v)) ≤ (R c ^ 7)^7 := by
    unfold discr
    rw [← h7]
    refine costProdM _ _ _ (fun i _ => prod_pos fun j _ => ?_) (fun i hi => ?_) (by positivity)
    · split <;> omega
    refine costProdM _ _ _ (fun j _ => ?_) (fun j hj => ?_) hr
    · split <;> omega
    split
    · simpa [cost] using (show 1 ≤ R c from hrc)
    · rename_i h
      obtain ⟨d,hd,he⟩ := repDiff hi hj h
      rw [he]
      exact hmax d hd
  have h := pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans (one_le_cost _)) 7)
    (pow_le_pow_left₀ (zero_le_one.trans (one_le_cost _)) H 7) 3
  refine h.trans (le_trans ?_ (single_le_sum
    (f := fun d => feeM (7*7*7*3) (valM N n u v d)) (fun _ _ => feePos _ _) hc))
  simp only [← pow_mul]
  exact le_rfl

private def billM (k : ℕ) := 2 * (1 + exp ((2:ℝ)^k) * 100)

private lemma billPos (k : ℕ) : 0 < billM k := by unfold billM; positivity

private lemma linearM (N k : ℕ) (hN : 0 < N) (S : Finset ℕ) (f : ℕ → ℤ)
    (h : Function.Injective f) (hb : ∀ i ∈ S, |f i| ≤ 100*(N:ℤ)) :
    ∑ i ∈ S, feeM k (f i) ≤ billM k * N := by
  let g := fun i => (decide (f i < 0), (f i).natAbs)
  have hg : Function.Injective g := by
    intro i j he
    simp only [g,Prod.mk.injEq,decide_eq_decide] at he
    apply h
    omega
  have hsub : S.image g ⊆ (univ : Finset Bool) ×ˢ Icc 0 (100*N) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := abs_le.mp (hb i hi)
    exact mem_product.mpr ⟨mem_univ _, mem_Icc.mpr ⟨Nat.zero_le _, by simp only [g]; omega⟩⟩
  have h0 : ∑ i ∈ Icc 0 (100*N), cost i ^ k ≤ (1 + exp (2^k)*100)*(N:ℝ) := by
    rw [show Icc 0 (100*N) = insert 0 (Icc 1 (100*N)) by ext; simp; omega, sum_insert (by simp)]
    have hc := costMoment (100*N) k
    have ho : cost 0 = 1 := by simp [cost]
    have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
    rw [ho,one_pow]
    push_cast at hc
    linarith
  calc
    _ = ∑ x ∈ S.image g, cost x.2 ^ k := by rw [sum_image hg.injOn]; rfl
    _ ≤ ∑ x ∈ (univ : Finset Bool) ×ˢ Icc 0 (100*N), cost x.2 ^ k :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        pow_nonneg (zero_le_one.trans (one_le_cost _)) _
    _ ≤ _ := by
      rw [sum_product]
      dsimp only
      rw [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, billM, mul_assoc]
      exact_mod_cast mul_le_mul_of_nonneg_left h0 (by norm_num : (0:ℝ) ≤ 2)

private lemma valBound {N n u v : ℕ} {c : Co} (hc : c ∈ slopes) (hn : n ∈ targ N)
    (hu : u ∈ off N) (hv : v ∈ off N) : |valM N n u v c| ≤ 100*(N:ℤ) := by
  simp only [slopes,mem_erase,mem_product,targ,off,mem_Icc] at hc hn hu hv
  have h (a b : ℤ) (ha : -2 ≤ a ∧ a ≤ 2) (hb : |b| ≤ 4*(N:ℤ)) :
      |a*b| ≤ 8*(N:ℤ) := by
    rw [abs_mul]
    exact (mul_le_mul (abs_le.mpr ha) hb (abs_nonneg b) (by norm_num)).trans_eq (by ring)
  have h1 : |c.1 * n| ≤ 46*(N:ℤ) := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg n)]
    exact (mul_le_mul (abs_le.mpr hc.2.1) (show (n:ℤ) ≤ 23*N by omega)
      (Int.natCast_nonneg n) (by norm_num)).trans_eq (by ring)
  unfold valM
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add h1 (h _ _ hc.2.2.1 (abs_le.mpr (by omega)))))
    (h _ _ hc.2.2.2 (abs_le.mpr (by omega)))).trans ?_)
  omega

private lemma outerM {N : ℕ} (k : ℕ) (s t : Finset ℕ)
    (hs : s.card ≤ 24*N) (ht : t.card ≤ 24*N) (f : ℕ → ℕ → ℝ)
    (hf : ∀ i ∈ s, ∀ j ∈ t, f i j ≤ billM k * N) :
    ∑ i ∈ s, ∑ j ∈ t, f i j ≤ 24*24*billM k*(N:ℝ)^3 := by
  have := billPos k
  refine (sum_le_sum fun i hi => sum_le_sum fun j hj => hf i hi j hj).trans ?_
  simp only [sum_const,nsmul_eq_mul]
  have hs' : (s.card:ℝ) ≤ 24*N := by exact_mod_cast hs
  have ht' : (t.card:ℝ) ≤ 24*N := by exact_mod_cast ht
  refine (mul_le_mul hs' (mul_le_mul_of_nonneg_right ht' (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  ring

private lemma slopeM {N : ℕ} (hN : 0 < N) (k : ℕ) (c : Co) (hc : c ∈ slopes) :
    ∑ n ∈ targ N, ∑ u ∈ off N, ∑ v ∈ off N, feeM k (valM N n u v c) ≤
      24*24*billM k*(N:ℝ)^3 := by
  have ht : (targ N).card ≤ 24*N := by rw [targ,Nat.card_Icc]; omega
  have ho : (off N).card ≤ 24*N := by rw [off,Nat.card_Icc]; omega
  by_cases hv : c.2.2 ≠ 0
  · apply outerM k _ _ ht ho
    intro n hn u hu
    refine linearM N k hN _ (fun v => valM N n u v c) ?_ (fun _ => valBound hc hn hu)
    intro x y h
    simp only [valM,add_right_inj,mul_right_inj' hv,sub_left_inj,Int.natCast_inj] at h
    exact h
  by_cases hu : c.2.1 ≠ 0
  · simp_rw [show ∀ n, (∑ u ∈ off N, ∑ v ∈ off N, feeM k (valM N n u v c)) =
        ∑ v ∈ off N, ∑ u ∈ off N, feeM k (valM N n u v c) from fun _ => sum_comm]
    apply outerM k _ _ ht ho
    intro n hn v hv'
    refine linearM N k hN _ (fun u => valM N n u v c) ?_ (fun _ h => valBound hc hn h hv')
    intro x y h
    simp only [valM,add_left_inj,add_right_inj,mul_right_inj' hu,sub_left_inj,Int.natCast_inj] at h
    exact h
  have hn : c.1 ≠ 0 := by
    intro hz
    exact (mem_erase.mp hc).1 (Prod.ext hz (Prod.ext (not_ne_iff.mp hu) (not_ne_iff.mp hv)))
  rw [sum_comm]
  simp_rw [show ∀ u, (∑ n ∈ targ N, ∑ v ∈ off N, feeM k (valM N n u v c)) =
      ∑ v ∈ off N, ∑ n ∈ targ N, feeM k (valM N n u v c) from fun _ => sum_comm]
  apply outerM k _ _ ho ho
  intro u hu' v hv'
  refine linearM N k hN _ (fun n => valM N n u v c) ?_ (fun _ h => valBound hc h hu' hv')
  intro x y h
  simp only [valM,add_left_inj,mul_right_inj' hn,Int.natCast_inj] at h
  exact h

theorem moment : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    total N (fun n u v => (W N n u v)^3) ≤ C*(N:ℝ)^3 := by
  let k := 7*7*7*3
  have hb := billPos k
  refine ⟨(slopes.card:ℝ)*(24*24*billM k)+1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  let F := fun n u v c => feeM k (valM N n u v c)
  unfold total
  calc
    _ ≤ ∑ n ∈ targ N, ∑ u ∈ off N, ∑ v ∈ off N, ∑ c ∈ slopes, F n u v c := by
      refine sum_le_sum fun n hn => sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
      split
      · exact pointM hN hn hu hv (by assumption)
      · exact sum_nonneg fun _ _ => feePos _ _
    _ = ∑ c ∈ slopes, ∑ n ∈ targ N, ∑ u ∈ off N, ∑ v ∈ off N, F n u v c := by
      simp_rw [show ∀ n u, (∑ v ∈ off N, ∑ c ∈ slopes, F n u v c) =
        ∑ c ∈ slopes, ∑ v ∈ off N, F n u v c from fun _ _ => sum_comm]
      simp_rw [show ∀ n, (∑ u ∈ off N, ∑ c ∈ slopes, ∑ v ∈ off N, F n u v c) =
        ∑ c ∈ slopes, ∑ u ∈ off N, ∑ v ∈ off N, F n u v c from fun _ => sum_comm]
      exact sum_comm
    _ ≤ _ := by
      refine (sum_le_sum fun c hc => slopeM hN k c hc).trans ?_
      rw [sum_const,nsmul_eq_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
end Crown
