import Conjectures.TriangleLogSaving.Gb04.Plenty
import Conjectures.TriangleLogSaving.Gb04.Board

-- Adapted from our GB03 with original credits.
-- Adapted from our GL05.
-- Adapted from our GQ03 with original credits.
namespace ReedK
open Finset Filter Real
open scoped Classical
noncomputable section

def unit (k h r : ℕ) : V := ⟨(h:ℤ)+(20000*(k:ℤ)+2)*r,r,k⟩
def rowOK (M : ℕ) (v : V) (r : ℕ) (i : Fin 10) (x : ℕ) : Prop :=
  ∀ j ∈ offs v.k i, center M v ((x:ℤ)+j*r) ∧
    ((x:ℤ)+j*r) % 5 = (if i=5 then 4 else 1) ∧
    if h : i.val < 5 then ∀ a ∈ gain v.k ⟨i.val,h⟩, ((x:ℤ)+j*r+a*R v).toNat.Prime
    else ∀ d ∈ arms v, ((x:ℤ)+j*r+d).toNat.Prime

private def aa (k : ℕ) := (univ.image (ds k)) ∪ univ.image (fun i => -ds k i)
private def pp (k : ℕ) : Finset ℤ := {20000*(k:ℤ)+1,20000*(k:ℤ)-1,-20000*(k:ℤ)+1,-20000*(k:ℤ)-1}
private def ww : Finset ℤ := {1,-1}
private def need (k : ℕ) (i : Fin 10) := if h : i.val < 5 then gain k ⟨i.val,h⟩ else aa k
private def leftP (k : ℕ) (i : Fin 10) := (offs k i).biUnion fun j =>
  (pp k ∪ need k i).image fun b => j+(20000*(k:ℤ)+1)+b
private def rightP (k : ℕ) (i : Fin 10) := (offs k i).biUnion fun j => ww.image fun b => 1-j-b
private def roughP (k : ℕ) (i : Fin 10) := (offs k i).biUnion fun j =>
  (aa k \ need k i).image fun b => j+(20000*(k:ℤ)+1)+b
private def avoidP (k : ℕ) (i : Fin 10) := (offs k i).biUnion fun j =>
  (ww.image fun b => 1-j+40000*(k:ℤ)-b) ∪ ((aa k).image fun b => 1-j+20000*(k:ℤ)-b)

private lemma offBound (k : ℕ) (hk : 0 < k) (i : Fin 10) :
    0 ∈ offs k i ∧ (offs k i).card ≤ 4 ∧
    (i.val < 5 → offs k i = {0}) ∧ ∀ j ∈ offs k i, 0 ≤ j ∧ j ≤ 9000*(k:ℤ) := by
  have h4 (a b c : ℤ) : ({0,a,b,c} : Finset ℤ).card ≤ 4 := by
    exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans
      (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))))
  fin_cases i <;> norm_num [offs,ds,h4] <;> try omega
  constructor
  · apply (card_insert_le ..).trans; simp
  · omega

private lemma ab (k : ℕ) (hk : 0 < k) (b : ℤ) (hb : b ∈ aa k) :
    -5000*(k:ℤ) ≤ b ∧ b ≤ 5000*(k:ℤ) := by
  rcases mem_union.mp hb with h|h <;> obtain ⟨i,_,rfl⟩ := mem_image.mp h <;>
    fin_cases i <;> simp [ds] <;> omega

private lemma cards (k : ℕ) (hk : 0 < k) (i : Fin 10) :
    (leftP k i).card + (rightP k i).card ≤ (if i.val < 5 then 7 else 64) ∧
    (roughP k i).card ≤ if i.val < 5 then 9 else 0 := by
  have ha : (aa k).card ≤ 10 := card_union_le .. |>.trans
    (Nat.add_le_add (card_image_le.trans (by simp : (univ : Finset (Fin 5)).card ≤ 5))
      (card_image_le.trans (by simp : (univ : Finset (Fin 5)).card ≤ 5)))
  have hp : (pp k).card ≤ 4 := by
    unfold pp
    iterate 3 apply (card_insert_le ..).trans; apply Nat.succ_le_succ
    simp
  have hw : ww.card = 2 := by decide
  obtain ⟨_,ho,he,_⟩ := offBound k hk i
  have hh := card_union_le (pp k) (need k i)
  suffices (offs k i).card * (pp k ∪ need k i).card + (offs k i).card * ww.card ≤
        (if i.val < 5 then 7 else 64) ∧ (offs k i).card * (aa k \ need k i).card ≤
        (if i.val < 5 then 9 else 0) by
    refine ⟨le_trans (Nat.add_le_add (card_biUnion_le.trans ?_) (card_biUnion_le.trans ?_)) this.1,
      card_biUnion_le.trans (le_trans ?_ this.2)⟩
    all_goals rw [← smul_eq_mul (offs k i).card, ← sum_const]; exact sum_le_sum fun _ _ => card_image_le
  by_cases hi : i.val < 5
  · have hm : ds k ⟨i.val,hi⟩ ∈ aa k := mem_union_left _ (mem_image_of_mem _ (mem_univ _))
    simp [hi,he hi,need,gain,sdiff_singleton_eq_erase,card_erase_of_mem hm] at hh ⊢
    omega
  · simp [hi,need] at hh ⊢
    exact (Nat.add_le_add (Nat.mul_le_mul ho (show (pp k ∪ aa k).card ≤ 14 by omega))
      (Nat.mul_le_mul ho hw.le))

private lemma ppBound (k : ℕ) (hk : 0 < k) (b : ℤ) (hb : b ∈ pp k) :
    -21000*(k:ℤ) ≤ b ∧ b ≤ 21000*(k:ℤ) ∧ b ∉ aa k := by
  simp only [pp,mem_insert,mem_singleton] at hb
  refine ⟨by omega,by omega,?_⟩
  intro ha
  have := ab k hk b ha
  omega

private lemma config (k : ℕ) (hk : 0 < k) (i : Fin 10) :
    leftP k i ⊆ window (100000*k) ∧ rightP k i ⊆ window (100000*k) ∧
    roughP k i ⊆ window (100000*k) ∧ avoidP k i ⊆ window (100000*k) ∧
    0 ∈ leftP k i ∧ 0 ∈ rightP k i ∧
    Disjoint (leftP k i) (roughP k i) ∧ Disjoint (avoidP k i) (rightP k i) := by
  obtain ⟨hz,_,he,hs⟩ := offBound k hk i
  have hw : ∀ b ∈ ww, -1 ≤ b ∧ b ≤ 1 := by decide
  have hr (x : ℤ) (hx : x ∈ rightP k i) : -9000*(k:ℤ) ≤ x ∧ x ≤ 2 := by
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    have := hw b hb
    have := hs j hj
    omega
  have hu (x : ℤ) (hx : x ∈ avoidP k i) : 2 < x ∧ x ≤ 50000*(k:ℤ) := by
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hx
    have := hs j hj
    rcases mem_union.mp h with h|h
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      have := hw b hb
      omega
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      have := ab k hk b hb
      omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    have := hs j hj
    have hn : need k i ⊆ aa k := by
      unfold need
      split
      · simp only [gain,singleton_subset_iff]
        exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
      exact Subset.rfl
    rcases mem_union.mp hb with hb|hb
    · have := ppBound k hk b hb
      exact mem_Icc.mpr (by omega)
    · have := ab k hk b (hn hb)
      exact mem_Icc.mpr (by omega)
  · intro x hx
    have := hr x hx
    exact mem_Icc.mpr (by omega)
  · intro x hx
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    have := hs j hj
    have := ab k hk b (mem_sdiff.mp hb).1
    exact mem_Icc.mpr (by omega)
  · intro x hx
    have := hu x hx
    exact mem_Icc.mpr (by omega)
  · exact mem_biUnion.mpr ⟨0,hz,mem_image.mpr ⟨-20000*(k:ℤ)-1,mem_union_left _ (by simp [pp]),by ring⟩⟩
  · exact mem_biUnion.mpr ⟨0,hz,mem_image.mpr ⟨1,by decide,by decide⟩⟩
  · refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    obtain ⟨hb,hn⟩ := mem_sdiff.mp hb
    by_cases hi : i.val < 5
    · obtain ⟨l,hl,h⟩ := mem_biUnion.mp hx
      obtain ⟨a,ha,ha'⟩ := mem_image.mp h
      rw [he hi,mem_singleton] at hj hl
      have : a = b := by omega
      subst a
      exact (ppBound k hk b ((mem_union.mp ha).resolve_right hn)).2.2 hb
    exact hn (by simpa [need,hi] using hb)
  · exact disjoint_left.mpr fun x hx hy => not_lt_of_ge (hr x hy).2 (hu x hx).1

private lemma armCode {k h r : ℕ} {d : ℤ} (hd : d ∈ arms (unit k h r)) :
    ∃ b ∈ aa k, d = b*r := by
  rcases mem_union.mp hd with hd|hd
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact ⟨ds k i,mem_union_left _ (mem_image_of_mem _ (mem_univ i)),rfl⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    exact ⟨-ds k i,mem_union_right _ (mem_image_of_mem _ (mem_univ i)),by rw [neg_mul]; rfl⟩

private lemma primeRough {p M : ℕ} (hp : p.Prime) (hm : 2000 ≤ M) (hl : M ≤ 4*p) :
    √(log (23*M:ℝ)) < log p.minFac := by
  rw [hp.minFac_eq]
  have ht : (500:ℝ) ≤ p := by exact_mod_cast (by omega : 500 ≤ p)
  have hu : (M:ℝ) ≤ 4*p := by exact_mod_cast hl
  have h : 2 < log p := by
    rw [Real.lt_log_iff_exp_lt (by positivity), show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hs := Real.log_le_log (show (0:ℝ) < 23*M by positivity)
    (show (23:ℝ)*M ≤ (p:ℝ)^2 by nlinarith)
  rw [Real.log_pow] at hs
  norm_num at hs
  exact Real.sqrt_lt' (by linarith) |>.mpr (by nlinarith)

private lemma convertRow {k M h r x : ℕ} (hk : 0 < k) {i : Fin 10} (hm : 2000 ≤ M) (hc : chart (100000*k) M h r)
    (hx : viable (100000*k) M h r (decide (i = 5)) (leftP k i) (rightP k i) (roughP k i) (avoidP k i) x) :
    rowOK M (unit k h r) r i (x+(20000*k+1)*r) := by
  obtain ⟨hmh,hh,_,hr,_,hd⟩ := hc
  obtain ⟨hx,hu,he,hp,hq,hj,ht⟩ := hx
  intro j hjs
  change j ∈ offs k i at hjs
  have hs := (offBound k hk i).2.2.2
  have hrk : (r:ℤ) ≤ (k:ℤ)*r := by simpa using mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ k by omega) (Int.natCast_nonneg r)
  simp only [Nat.mul_assoc] at hx hr
  have htkr : (↑(k*r) : ℤ) = (k:ℤ)*r := by simp
  obtain ⟨jl,ju⟩ := hs j hjs
  have jp := mul_nonneg jl (Int.natCast_nonneg r)
  have jq := mul_le_mul_of_nonneg_right ju (Int.natCast_nonneg r)
  rw [mul_assoc] at jq
  have pr (b : ℤ) (hb : b ∈ pp k ∪ need k i) :
      ((x:ℤ)+(20000*(k:ℤ)+1)*r+j*r+b*r).toNat.Prime := by
    have h1 := hp (j+(20000*(k:ℤ)+1)+b) (mem_biUnion.mpr ⟨j,hjs,mem_image.mpr ⟨b,hb,rfl⟩⟩)
    convert h1 using 2
    ring
  refine ⟨?_,?_,?_⟩
  · unfold center
    push_cast
    rw [show H (unit k h r) = (h:ℤ)+(20000*(k:ℤ)+2)*r from rfl, show S (unit k h r) = 20000*((k:ℤ)*r) from rfl]
    simp only [add_mul,mul_assoc,one_mul]
    refine ⟨⟨by omega, by omega⟩,?_,?_,?_⟩
    · intro b hb
      have hcode : ∃ a ∈ ww, b = a*r := by
        simp only [wings,mem_insert,mem_singleton] at hb
        rcases hb with rfl|rfl
        · exact ⟨1,by decide,by rw [one_mul]; rfl⟩
        · exact ⟨-1,by decide,by rw [neg_mul,one_mul]; rfl⟩
      obtain ⟨a,ha,rfl⟩ := hcode
      constructor
      · convert hq (1-j-a) (mem_biUnion.mpr ⟨j,hjs,mem_image.mpr ⟨a,ha,rfl⟩⟩) using 2
        ring
      · convert hj (1-j+40000*(k:ℤ)-a) (mem_biUnion.mpr ⟨j,hjs,mem_union_left _
          (mem_image.mpr ⟨a,ha,rfl⟩)⟩) using 3
        ring
    · intro b hb
      simp only [ports,mem_insert,mem_singleton] at hb
      rcases hb with rfl|rfl|rfl|rfl
      · convert pr (20000*(k:ℤ)+1) (mem_union_left _ (by simp [pp])) using 2
        simp [S,B,R,unit]; ring
      · convert pr (20000*(k:ℤ)-1) (mem_union_left _ (by simp [pp])) using 2
        simp [S,B,R,unit]; ring
      · convert pr (-20000*(k:ℤ)+1) (mem_union_left _ (by simp [pp])) using 2
        simp [S,B,R,unit]; ring
      · convert pr (-20000*(k:ℤ)-1) (mem_union_left _ (by simp [pp])) using 2
        simp [S,B,R,unit]; ring
    · intro d hd'
      obtain ⟨b,hb,rfl⟩ := armCode hd'
      constructor
      · convert hj (1-j+20000*(k:ℤ)-b) (mem_biUnion.mpr ⟨j,hjs,mem_union_right _
          (mem_image.mpr ⟨b,hb,rfl⟩)⟩) using 3
        ring
      · have le : (((h:ℤ)+(20000*((k:ℤ)*r)+2*r)+20000*((k:ℤ)*r)).toNat:ℝ) ≤ 23*M := by
          exact_mod_cast (show ((h:ℤ)+(20000*((k:ℤ)*r)+2*r)+20000*((k:ℤ)*r)).toNat ≤ 23*M by omega)
        refine lt_of_le_of_lt (Real.sqrt_le_sqrt (Real.log_le_log
          (by exact_mod_cast (show 0 < ((h:ℤ)+(20000*((k:ℤ)*r)+2*r)+20000*((k:ℤ)*r)).toNat by omega)) le)) ?_
        by_cases hn : b ∈ need k i
        · have bl := mul_le_mul_of_nonneg_right
            ((ab k hk b hb).1) (Int.natCast_nonneg r)
          rw [mul_assoc] at bl
          have hprime := pr b (mem_union_right _ hn)
          simp only [add_mul,mul_assoc,one_mul] at hprime
          apply primeRough hprime hm
          omega
        convert ht (j+(20000*(k:ℤ)+1)+b) (mem_biUnion.mpr ⟨j,hjs,
          mem_image.mpr ⟨b,mem_sdiff.mpr ⟨hb,hn⟩,rfl⟩⟩) using 1
        rw [show (x:ℤ)+(20000*((k:ℤ)*r)+r)+j*r+b*r = x+(j+(20000*(k:ℤ)+1)+b)*r by ring]
  · have h5 : (5:ℤ) ∣ (r:ℤ) := by exact_mod_cast dvd_trans (by decide : 5 ∣ 10) hd
    push_cast
    rw [Int.add_emod, Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right h5 j),
        Int.add_emod (x:ℤ), Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right h5 (20000*(k:ℤ)+1))]
    simpa using he
  · push_cast
    split
    · rename_i hi
      intro a ha
      exact pr a (mem_union_right _ (by simpa [need,hi,unit] using ha))
    · rename_i hi
      intro d hd'
      obtain ⟨b,hb,rfl⟩ := armCode hd'
      exact pr b (mem_union_right _ (by simpa [need,hi] using hb))

theorem petals (k : ℕ) (hk : 0 < k) :
   ∃ c : ℝ, 0 < c ∧ ∀ M₀ : ℕ, ∃ M h r : ℕ, M₀ ≤ M ∧ chart (100000*k) M h r ∧
     ∀ i : Fin 10, ∃ T : Finset ℕ,
       (∀ x ∈ T, rowOK M (unit k h r) r i x) ∧
       c*M ≤ T.card * (log M)^(if i.val < 5 then (7:ℕ) else 64) *
         (√(log M))^(if i.val < 5 then (9:ℕ) else 0) := by
  obtain ⟨c,hc,hp⟩ := plenty (100000*k) (by omega)
  refine ⟨c,hc,?_⟩
  intro M₀
  obtain ⟨M,h,r,hM,ha,hp⟩ := hp (max 2000 M₀)
  refine ⟨M,h,r,(le_max_right _ _).trans hM,ha,?_⟩
  intro i
  obtain ⟨hl,hr,ht',hj,h0,h1,hdis',hdis⟩ := config k hk i
  obtain ⟨hsize,hrough⟩ := cards k hk i
  obtain ⟨T,ht,hc'⟩ := hp (decide (i=5)) _ _ _ _ hl hr ht' hj h0 h1 hdis' hdis
  refine ⟨T.image (· + (20000*k+1)*r),?_,hc'.trans ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact convertRow hk ((le_max_left _ _).trans hM) ha (ht x hx)
  rw [card_image_of_injective _ (fun _ _ e => Nat.add_right_cancel e)]
  have hlog : 1 ≤ log M := by
    rw [← Real.exp_le_exp, Real.exp_log (by exact_mod_cast (by omega : 0 < M))]
    exact Real.exp_one_lt_d9.le.trans (by
      have hM' : (2000:ℝ) ≤ M := by exact_mod_cast (by omega : 2000 ≤ M)
      linarith)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog hsize) (by positivity))
    (pow_le_pow_right₀ (Real.one_le_sqrt.mpr hlog) hrough) (by positivity) (by positivity)

end
end ReedK
