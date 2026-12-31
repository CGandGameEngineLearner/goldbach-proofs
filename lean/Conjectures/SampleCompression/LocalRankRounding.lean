import Mathlib
/- Support reduction lemmas from Conjectures.SampleCompression.InitialSupportRounding,
Goldbach-Proofs contributors, Apache-2.0. SHA256 b144a8b9df68b9f3402e677c7e7fc573920e3b41eaed4e5764403d2c9f36b5c7.
The independent-row reduction at the end is new. -/
namespace RankTransfer1503

/- Finite positive correction with fixed message masses. The samples may
   have different lengths. No decoder receives a length or a side bit.
   The terminology column refers to a pair (message, prediction). -/
namespace SCRepairPI4
open Finset
open scoped Classical
noncomputable section
variable {I S T : Type} [Fintype I] [Fintype T]
def supp (p : I → ℝ) : Finset I := univ.filter (fun i => 0 < p i)
@[simp] theorem in_supp {p : I → ℝ} {i : I} : i ∈ supp p ↔ 0 < p i := by simp [supp]

/-- Move along an invisible direction until a positive coordinate vanishes. -/
theorem boundary {p v : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hv : ∀ i, v i ≠ 0 → 0 < p i) (nz : ∃ i, v i ≠ 0) :
    ∃ r : ℝ, (∀ i, 0 ≤ p i + r * v i) ∧
      supp (fun i => p i + r * v i) ⊂ supp p := by
  have step (w : I → ℝ) (ok : ∀ i, w i ≠ 0 → 0 < p i) (pos : ∃ i, 0 < w i) :
      ∃ r : ℝ, (∀ i, 0 ≤ p i - r * w i) ∧
        supp (fun i => p i - r * w i) ⊂ supp p := by
    obtain ⟨i,hi⟩ := pos
    obtain ⟨j,hj,least⟩ := exists_min_image (supp w) (fun i => p i / w i)
      ⟨i,in_supp.mpr hi⟩
    have h := in_supp.mp hj
    have posj := ok j h.ne'
    have hr := div_pos posj h
    refine ⟨p j / w j,?_,?_,?_⟩
    · intro a
      apply sub_nonneg.mpr
      by_cases ha : 0 < w a
      · exact (le_div_iff₀ ha).mp (least a (in_supp.mpr ha))
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hr.le (not_lt.mp ha)) (hp a)
    · intro a ha
      by_cases hw : w a = 0
      · simpa [hw] using ha
      · exact in_supp.mpr (ok a hw)
    · intro sub
      have ht := in_supp.mp (sub (in_supp.mpr posj))
      simp [div_mul_cancel₀ _ h.ne'] at ht
  obtain ⟨i,hi⟩ := nz
  rcases lt_or_gt_of_ne hi with h|h
  · obtain ⟨r,hr,hs⟩ := step (fun j => -v j) (by simpa using hv) ⟨i,neg_pos.mpr h⟩
    exact ⟨r,by simpa using hr,by simpa using hs⟩
  · obtain ⟨r,hr,hs⟩ := step v hv ⟨i,h⟩
    exact ⟨-r,by simpa [sub_eq_add_neg] using hr,by simpa [sub_eq_add_neg] using hs⟩

def mass (g : I → T) (p : I → ℝ) (t : T) := ∑ i, if g i = t then p i else 0
def score (A : S → I → ℝ) (p : I → ℝ) (s : S) := ∑ i, A s i * p i
def fixed (g : I → T) (A : S → I → ℝ) (p : I → ℝ) (s : S) : Prop :=
  ∃ t, ∀ i ∈ supp p, g i = t → A s i = 1
def good (g : I → T) (A : S → I → ℝ) (L : S → ℝ) (p : I → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∀ t, mass g p t = 1) ∧ ∀ s, fixed g A p s ∨ L s ≤ score A p s
def rigid (g : I → T) (A : S → I → ℝ) (p : I → ℝ) : Prop :=
  ∀ v : I → ℝ, (∀ i, v i ≠ 0 → 0 < p i) → (∀ t, mass g v t = 0) →
    (∀ s, ¬fixed g A p s → score A v s = 0) → ∀ i, v i = 0
variable {g : I → T} {A : S → I → ℝ} {L : S → ℝ} {p : I → ℝ}

omit [Fintype T] in
theorem reduce (ok : good g A L p) :
    ∃ q, good g A L q ∧ supp q ⊆ supp p ∧ rigid g A q := by
  let P := fun n : ℕ => ∃ q, good g A L q ∧ supp q ⊆ supp p ∧ (supp q).card = n
  have ex : ∃ n, P n := ⟨_,p,ok,Subset.refl _,rfl⟩
  obtain ⟨q,hq,hsub,he⟩ := Nat.find_spec ex
  refine ⟨q,hq,hsub,?_⟩
  intro v hv hm hs
  by_contra! bad
  obtain ⟨r,nn,sm⟩ := boundary hq.1 hv bad
  let w := fun i => q i + r * v i
  have gw : good g A L w := by
    refine ⟨nn,?_,?_⟩
    · intro t
      calc
        mass g w t = mass g q t + r * mass g v t := by
          unfold mass
          rw [mul_sum,← sum_add_distrib]
          apply sum_congr rfl
          intro i _
          by_cases h : g i = t <;> simp [h,w]
        _ = 1 := by rw [hm, hq.2.1]; ring
    · intro s
      by_cases h : fixed g A q s
      · obtain ⟨t,ht⟩ := h
        exact .inl ⟨t,fun i hi => ht i (sm.1 hi)⟩
      · right
        have eq : score A w s = score A q s + r * score A v s := by
          unfold score
          rw [mul_sum,←sum_add_distrib]
          apply sum_congr rfl
          intro i _
          dsimp [w]
          ring
        rw [eq,hs s h,mul_zero,add_zero]
        exact (hq.2.2 s).resolve_left h
  have lower : Nat.find ex ≤ (supp w).card :=
    Nat.find_min' ex ⟨w,gw,Subset.trans sm.1 hsub,rfl⟩
  exact (not_lt_of_ge (lower))
    (he ▸ card_lt_card sm : (supp w).card < Nat.find ex)

/-- Rows in B detect all score changes of samples not yet fixed.
    It suffices to take a basis modulo the message-mass rows. -/
def detects (g : I → T) (A : S → I → ℝ) (p : I → ℝ) (B : Finset S) : Prop :=
  ∀ v : I → ℝ, (∀ i, v i ≠ 0 → 0 < p i) → (∀ t, mass g v t = 0) →
    (∀ b ∈ B, score A v b = 0) → ∀ s, ¬fixed g A p s → score A v s = 0

theorem rank_bound (h : rigid g A p) {B : Finset S} (hd : detects g A p B) :
    (supp p).card ≤ Fintype.card T + B.card := by
  let col : ↥(supp p) → T ⊕ ↥B → ℝ :=
    fun i => Sum.elim (fun t => if g i.val = t then 1 else 0) (fun s => A s.val i.val)
  have lin : LinearIndependent ℝ col := by
    apply Fintype.linearIndependent_iff.mpr
    intro u hu
    let v : I → ℝ := fun i => if hi : i ∈ supp p then u ⟨i,hi⟩ else 0
    have hv : ∀ i, v i ≠ 0 → 0 < p i := by
      intro i ne
      by_contra bad
      exact ne (dite_eq_right (fun h => bad (in_supp.mp h)))
    have lift (f : I → ℝ) : ∑ i, f i * v i = ∑ i : ↥(supp p), f i.val * u i := by
      rw [← sum_subset (subset_univ (supp p)) (f:=fun i => f i * v i) (by
        intro x _ hx
        simp only [v,dite_eq_right hx,mul_zero])]
      rw [sum_subtype (supp p) (fun x => Iff.rfl : ∀ x, x ∈ supp p ↔ x ∈ supp p) (fun i => f i * v i)]
      apply sum_congr rfl
      intro i _
      simp only [v,dite_eq_left i.property]
    have hm : ∀ t, mass g v t = 0 := by
      intro t
      have e := congrFun hu (Sum.inl t)
      rw [show mass g v t = ∑ i, (if g i = t then (1:ℝ) else 0) * v i by
            simp [mass,ite_mul],lift]
      simpa [Finset.sum_apply,col,smul_eq_mul,mul_comm] using e
    have hs : ∀ b ∈ B, score A v b = 0 := by
      intro b hb
      have e := congrFun hu (Sum.inr ⟨b,hb⟩)
      unfold score
      rw [lift]
      simpa [Finset.sum_apply,col,smul_eq_mul,mul_comm] using e
    intro i
    simpa only [v,dite_eq_left i.property] using h v hv hm (hd v hv hm hs) i.val
  have e := lin.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe] at e
  exact e

def fibers (g : I → T) (p : I → ℝ) (t : T) := (supp p).filter (fun i => g i = t)
def flex (g : I → T) (p : I → ℝ) := univ.filter (fun t => 2 ≤ (fibers g p t).card)

omit [Fintype T] in
theorem fiber_one (ok : good g A L p) (t : T) : ∑ i ∈ fibers g p t, p i = 1 := by
  rw [←ok.2.1 t]
  unfold fibers mass
  rw [sum_filter]
  apply sum_subset (subset_univ _)
  intro i _ hi
  have e : p i = 0 := le_antisymm (not_lt.mp (fun h => hi (in_supp.mpr h))) (ok.1 i)
  simp [e]

omit [Fintype T] in
theorem available (ok : good g A L p) (t : T) : (fibers g p t).Nonempty := by
  by_contra h
  have e := fiber_one ok t
  rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at e
  exact zero_ne_one e

theorem count_flex (ok : good g A L p) : Fintype.card T + (flex g p).card ≤ (supp p).card := by
  have le (t : T) : 1 + (if 2 ≤ (fibers g p t).card then 1 else 0) ≤ (fibers g p t).card := by
    have := card_pos.mpr (available ok t)
    split <;> omega
  have h := sum_le_sum (s:=univ) (fun t _ => le t)
  rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,←card_filter] at h
  have eq : ∑ t, (fibers g p t).card = (supp p).card := by
    simpa [fibers] using sum_fiberwise (supp p) g (fun _ => (1:ℕ))
  rw [eq] at h
  exact h

def gain (g : I → T) (A : S → I → ℝ) (p : I → ℝ) (s : S) (t : T) :=
  ∑ i ∈ fibers g p t, A s i * p i
theorem total_gain (ok : good g A L p) (s : S) : ∑ t, gain g A p s t = score A p s := by
  unfold score gain fibers
  rw [sum_fiberwise (supp p) g (fun i => A s i * p i)]
  apply sum_subset (subset_univ _)
  intro i _ hi
  have e : p i = 0 := le_antisymm (not_lt.mp (fun h => hi (in_supp.mpr h))) (ok.1 i)
  simp [e]

omit [Fintype T] in
theorem gain_lt (ok : good g A L p) (binary : ∀ s i, A s i = 0 ∨ A s i = 1)
    {s : S} (h : ¬fixed g A p s) (t : T) : gain g A p s t < 1 := by
  unfold fixed at h
  push Not at h
  obtain ⟨j,hj,e,miss⟩ := h t
  rw [← fiber_one ok t]
  apply sum_lt_sum
  · intro i _
    rcases binary s i with u|u <;> simp [u,ok.1 i]
  · refine ⟨j,mem_filter.mpr ⟨hj,e⟩,?_⟩
    rw [(binary s j).resolve_right miss,zero_mul]
    exact in_supp.mp hj

theorem gain_zero (ok : good g A L p) (binary : ∀ s i, A s i = 0 ∨ A s i = 1)
    {s : S} (h : ¬fixed g A p s) {t : T} (ht : t ∉ flex g p) : gain g A p s t = 0 := by
  have l := gain_lt ok binary h t
  have e := fiber_one ok t
  have c := card_pos.mpr (available ok t)
  have ne : ¬2 ≤ (fibers g p t).card := fun hc => ht (mem_filter.mpr ⟨mem_univ _,hc⟩)
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (fibers g p t).card = 1 by omega)
  unfold gain at l ⊢
  rw [hi,sum_singleton] at e l ⊢
  rcases binary s i with a|a
  · simp [a]
  · simp [a,e] at l

def touch (g : I → T) (A : S → I → ℝ) (p : I → ℝ) (s : S) (t : T) : Prop :=
  ∃ i ∈ fibers g p t, A s i = 1
def light (g : I → T) (A : S → I → ℝ) (L : S → ℝ) (p : I → ℝ) : Prop :=
  ∃ B : Finset S, (∀ s ∈ B, ¬fixed g A p s) ∧ detects g A p B ∧
    ∀ t ∈ flex g p, ∑ s ∈ B, (if touch g A p s t then 1 / L s else 0) ≤ 1

theorem finish (ok : good g A L p) (binary : ∀ s i, A s i = 0 ∨ A s i = 1)
    (pos : ∀ s, 0 < L s) (h : rigid g A p) (thin : light g A L p) :
    ∀ s, fixed g A p s := by
  obtain ⟨B,hB,hd,bound⟩ := thin
  have cnt := count_flex ok
  have rk := rank_bound h hd
  have le : (flex g p).card ≤ B.card := by omega
  have each (s : S) (hs : ¬fixed g A p s) :
      1 ≤ ∑ t ∈ flex g p, gain g A p s t / L s := by
    rw [← sum_div, sum_subset (subset_univ _) (fun t _ ht => gain_zero ok binary hs ht),total_gain ok]
    rw [le_div_iff₀ (pos s), one_mul]
    exact (ok.2.2 s).resolve_left hs
  intro s0
  by_contra fail
  have ne : (flex g p).Nonempty := by
    by_contra emp
    have z := each s0 fail
    rw [not_nonempty_iff_eq_empty.mp emp,sum_empty] at z
    linarith
  have cost (t : T) (ht : t ∈ flex g p) :
      ∑ s ∈ B, gain g A p s t / L s < 1 := by
    have step (s : S) (hs : s ∈ B) : gain g A p s t / L s ≤
        (if touch g A p s t then 1 / L s else 0) := by
      split
      · exact (div_lt_div_of_pos_right (gain_lt ok binary (hB s hs) t) (pos s)).le
      · rename_i no
        have z : gain g A p s t = 0 := by
          apply sum_eq_zero
          intro i hi
          rw [(binary s i).resolve_right (fun yes => no ⟨i,hi,yes⟩),zero_mul]
        simp [z]
    by_cases someHit : ∃ s ∈ B, touch g A p s t
    · obtain ⟨s,hs,x⟩ := someHit
      apply lt_of_lt_of_le _ (bound t ht)
      apply sum_lt_sum step
      exact ⟨s,hs,by rw [ite_eq_left x]; exact div_lt_div_of_pos_right (gain_lt ok binary (hB s hs) t) (pos s)⟩
    · apply lt_of_le_of_lt (sum_le_sum step)
      rw [sum_eq_zero (fun s hs => ite_eq_right (fun h => someHit ⟨s,hs,h⟩))]
      exact zero_lt_one
  have a := sum_le_sum (fun s hs => each s (hB s hs))
  have b := sum_lt_sum_of_nonempty ne cost
  rw [sum_comm] at a
  have z := lt_of_le_of_lt a b
  simp only [sum_const,nsmul_eq_mul,mul_one] at z
  exact (not_lt_of_ge le) (by exact_mod_cast z)

theorem rounding (ok : good g A L p) (binary : ∀ s i, A s i = 0 ∨ A s i = 1)
    (pos : ∀ s, 0 < L s)
    (test : ∀ q, good g A L q → supp q ⊆ supp p → rigid g A q → light g A L q) :
    ∃ choose : T → I, (∀ t, g (choose t) = t ∧ choose t ∈ supp p) ∧
      ∀ s, ∃ t, A s (choose t) = 1 := by
  obtain ⟨q,hq,sub,r⟩ := reduce ok
  have solved := finish hq binary pos r (test q hq sub r)
  choose f hf using fun t => available hq t
  have aux (t : T) := mem_filter.mp (hf t)
  refine ⟨f,fun t => ⟨(aux t).2,sub (aux t).1⟩,?_⟩
  intro s
  obtain ⟨t,ht⟩ := solved s
  exact ⟨t,ht _ (aux t).1 (aux t).2⟩


/-- A criterion on the INITIAL support. For instance one can take B to
    be a basis of score functionals restricted to mass-zero perturbations. -/
def InitialTest (g : I → T) (A : S → I → ℝ) (L : S → ℝ) (p : I → ℝ) : Prop :=
  ∀ R : S → Prop, (∀ s, R s → ¬fixed g A p s) →
    ∃ B : Finset S, (∀ s ∈ B, R s) ∧
      (∀ v : I → ℝ, (∀ i, v i ≠ 0 → 0 < p i) → (∀ t, mass g v t = 0) →
        (∀ b ∈ B, score A v b = 0) → ∀ s, R s → score A v s = 0) ∧
      ∀ t : T, ∑ s ∈ B, (if touch g A p s t then 1 / L s else 0) ≤ 1

theorem initial_rounding (ok : good g A L p) (binary : ∀ s i, A s i = 0 ∨ A s i = 1)
    (pos : ∀ s, 0 < L s) (test : InitialTest g A L p) :
    ∃ choose : T → I, (∀ t, g (choose t) = t ∧ choose t ∈ supp p) ∧
      ∀ s, ∃ t, A s (choose t) = 1 := by
  apply rounding ok binary pos
  intro q _ sub _
  obtain ⟨B,hB,hd,hcost⟩ := test (fun s => ¬fixed g A q s) (by
    rintro s bad ⟨t,hit⟩
    exact bad ⟨t,fun i hi => hit i (sub hi)⟩)
  refine ⟨B,hB,?_,?_⟩
  · intro v hv hm hz s hs
    exact hd v (fun i hi => in_supp.mp (sub (in_supp.mpr (hv i hi)))) hm hz s hs
  · intro t _
    refine le_trans (sum_le_sum ?_) (hcost t)
    intro s _
    by_cases e : touch g A q s t
    · have ep : touch g A p s t := by
        obtain ⟨i,hi,yes⟩ := e
        obtain ⟨iq,gt⟩ := mem_filter.mp hi
        exact ⟨i,mem_filter.mpr ⟨sub iq,gt⟩,yes⟩
      simp only [ite_eq_left e, ite_eq_left ep,le_refl]
    · rw [ite_eq_right e]
      split
      · exact (one_div_pos.mpr (pos s)).le
      · exact le_rfl
end
end SCRepairPI4
end RankTransfer1503
open RankTransfer1503 in
theorem Conjectures.SampleCompression.LocalRankRounding : (by
  classical
  exact ∀ (I S T : Type) [Fintype I] [Fintype S] [Fintype T]
    (g : I → T) (A : S → I → ℝ) (L : S → ℝ) (p : I → ℝ),
    let supp := fun p : I → ℝ => Finset.univ.filter fun i => 0 < p i
    let mass := fun (p : I → ℝ) (t : T) => ∑ i, if g i = t then p i else 0
    let score := fun (p : I → ℝ) (s : S) => ∑ i, A s i * p i
    let fixed := fun (p : I → ℝ) (s : S) => ∃ t, ∀ i ∈ supp p, g i = t → A s i = 1
    let good := fun p : I → ℝ => (∀ i, 0 ≤ p i) ∧ (∀ t, mass p t = 1) ∧
      ∀ s, fixed p s ∨ L s ≤ score p s
    let fiber := fun (q : I → ℝ) (t : T) => (supp q).filter fun i => g i = t
    let touch := fun (q : I → ℝ) (s : S) (t : T) => ∃ i ∈ fiber q t, A s i = 1
    let mv := fun v : I → ℝ => (∀ i, v i ≠ 0 → 0 < p i) ∧ (∀ t, mass v t = 0)
    let row := fun (s : S) (v : {v : I → ℝ // mv v}) => score v.val s
    let sparse : Prop := ∀ t : T, ∀ B : Finset S,
      (∀ s ∈ B, ¬fixed p s ∧ touch p s t) →
      LinearIndependent ℝ (fun s : ↥B => row s.val) → (∑ s ∈ B, 1 / L s) ≤ 1
    good p → (∀ s i, A s i = 0 ∨ A s i = 1) → (∀ s, 0 < L s) →
    sparse →
    ∃ D : T → I, (∀ t, g (D t) = t ∧ D t ∈ supp p) ∧ ∀ s, ∃ t, A s (D t) = 1) := by
  classical
  intro I S T _ _ _ g A L p supp mass score fixed good fiber touch mv row sparse ok binary pos hs
  apply SCRepairPI4.initial_rounding (g:=g) (A:=A) (L:=L) (p:=p) ok binary pos
  intro R hr
  obtain ⟨b,hb,_,span,ind⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℝ row) (Set.empty_subset {s | R s})
  let B := b.toFinset
  have mem (s : S) : s ∈ B ↔ s ∈ b := Set.mem_toFinset
  refine ⟨B,fun s h => hb ((mem s).mp h),?_,?_⟩
  · intro v hp hm hz s h
    let w : {v : I → ℝ // mv v} := ⟨v,hp,hm⟩
    let ev : ({v : I → ℝ // mv v} → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj w
    have l : Submodule.span ℝ (row '' b) ≤ LinearMap.ker ev := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      exact LinearMap.mem_ker.mpr (hz i ((mem i).mpr hi))
    exact LinearMap.mem_ker.mp (l (span ⟨s,h,rfl⟩))
  · intro t
    let C := B.filter fun s => SCRepairPI4.touch g A p s t
    have sub (s : S) (h : s ∈ C) : s ∈ b := (mem s).mp (Finset.mem_filter.mp h).1
    rw [← Finset.sum_filter]
    apply hs t C
    · exact fun s h => ⟨hr s (hb (sub s h)),(Finset.mem_filter.mp h).2⟩
    · exact ind.mono (show (↑C : Set S) ⊆ b from fun s h => sub s h)
