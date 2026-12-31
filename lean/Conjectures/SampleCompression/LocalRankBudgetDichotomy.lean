import Mathlib

/- PI5 by uctpexx-hs, Goldbach-Proofs contributors, Apache-2.0.
   Local copy with renamed declarations. SHA256 703757a0cc1547d09808fec9f64d21e42d0171761ca3e8d787b9bb677d4ae59e. -/
/- Support reduction lemmas from Conjectures.SampleCompression.InitialSupportRounding,
Goldbach-Proofs contributors, Apache-2.0. SHA256 b144a8b9df68b9f3402e677c7e7fc573920e3b41eaed4e5764403d2c9f36b5c7.
The independent-row reduction at the end is new. -/
namespace PI8IProofRankTransfer1503

/- Finite positive correction with fixed message masses. The samples may
   have different lengths. No decoder receives a length or a side bit.
   The terminology column refers to a pair (message, prediction). -/
namespace PI8IProofSCRepairPI4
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
end PI8IProofSCRepairPI4
end PI8IProofRankTransfer1503
open PI8IProofRankTransfer1503 in
theorem PI8IProofPI8Embedded.localRankRounding : (by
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
  apply PI8IProofSCRepairPI4.initial_rounding (g:=g) (A:=A) (L:=L) (p:=p) ok binary pos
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
    let C := B.filter fun s => PI8IProofSCRepairPI4.touch g A p s t
    have sub (s : S) (h : s ∈ C) : s ∈ b := (mem s).mp (Finset.mem_filter.mp h).1
    rw [← Finset.sum_filter]
    apply hs t C
    · exact fun s h => ⟨hr s (hb (sub s h)),(Finset.mem_filter.mp h).2⟩
    · exact ind.mono (show (↑C : Set S) ⊆ b from fun s h => sub s h)
/- Adapted from ushuaia05, Goldbach-Proofs contributors, Apache-2.0.
   Extracted chooseAll only from Conjectures/Cuts/Refutec3ae28f452312ec8a13d268c.lean.
   SHA256 d19488de9df24b10731b720b7e897f2598a6c81637def020f1520c15df5e3cc5.
   Uses uctpexx-hs's verified LocalRankRounding. Only the general selection lemma is used. -/
namespace PI8IProofPI8Bridge
open Finset
theorem chooseAll (rank : (by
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
    ∃ D : T → I, (∀ t, g (D t) = t ∧ D t ∈ supp p) ∧ ∀ s, ∃ t, A s (D t) = 1))
    {T R S : Type} [Fintype T] [Fintype R] [Fintype S]
    (L : S → ℝ) (hL : ∀ s, 0 < L s)
    (hit : S → T × R → Prop) [d : ∀ s i, Decidable (hit s i)] (q : T × R → ℝ)
    (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ t, ∑ h : R, q (t,h) = 1)
    (hc : ∀ s, (∃ t, ∀ h, 0 < q (t,h) → hit s (t,h)) ∨
      L s ≤ ∑ i, if hit s i then q i else 0)
    (hs : ∀ t : T, ∀ B : Finset S,
      (∀ s ∈ B, ¬(∃ u, ∀ h, 0 < q (u,h) → hit s (u,h)) ∧ ∃ h, 0 < q (t,h) ∧ hit s (t,h)) →
      LinearIndependent ℝ (fun s : ↥B => fun v :
        {v : T × R → ℝ // (∀ i, v i ≠ 0 → 0 < q i) ∧ ∀ u, ∑ h, v (u,h) = 0} =>
         ∑ i, if hit s.val i then v.val i else 0) →
      (∑ s ∈ B, 1 / L s) ≤ 1) :
    ∃ D : T → R, (∀ t, 0 < q (t,D t)) ∧ ∀ s, ∃ t, hit s (t,D t) := by
  classical
  let A : S → T × R → ℝ := fun s i => if hit s i then 1 else 0
  have ih (s : S) (i : T × R) : A s i = 1 ↔ hit s i := by simp [A]
  have hab : ∀ s i, A s i = 0 ∨ A s i = 1 := by
    intro s i
    unfold A
    split <;> simp
  have mass (v : T × R → ℝ) (t : T) :
      (∑ i : T × R, if i.1 = t then v i else 0) = ∑ h, v (t,h) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  have score (v : T × R → ℝ) (s : S) :
      (∑ i, A s i * v i) = ∑ i, if hit s i then v i else 0 := by
    exact Finset.sum_congr rfl fun i _ => by by_cases hi : hit s i <;> simp [A,hi]
  have a := rank (T × R) S T Prod.fst A L q
  dsimp only at a
  have res : ∃ D : T → T × R, (∀ t, (D t).1 = t ∧
      D t ∈ univ.filter (fun i => 0 < q i)) ∧ ∀ s, ∃ t, A s (D t) = 1 := by
    refine a ⟨h0, fun t => (mass q t).trans (h1 t), ?_⟩ hab hL ?_
    · intro s
      rcases hc s with ⟨t,ht⟩ | h
      · refine Or.inl ⟨t, ?_⟩
        rintro ⟨u,r⟩ h0 (e : u = t)
        subst u
        exact (ih _ _).mpr (ht r (mem_filter.mp h0).2)
      · right
        rwa [score]
    · intro t B hB hlin
      apply hs t B
      · intro s h
        obtain ⟨hn, ⟨⟨u,r⟩,hm,hh⟩⟩ := hB s h
        have e : u = t := (mem_filter.mp hm).2
        subst u
        refine ⟨?_,r,(mem_filter.mp (mem_filter.mp hm).1).2,(ih _ _).mp hh⟩
        rintro ⟨i,hf⟩
        apply hn
        refine ⟨i, ?_⟩
        rintro ⟨j,z⟩ hj (e : j = i)
        subst j
        exact (ih _ _).mpr (hf z (mem_filter.mp hj).2)
      · rw [Fintype.linearIndependent_iff] at hlin ⊢
        intro c hc
        apply hlin c
        funext v
        have hv (u : T) : (∑ h, v.val (u,h)) = 0 := (mass v.val u).symm.trans (v.property.2 u)
        have hg := congrFun hc (⟨v.val, v.property.1, hv⟩ :
          {w : T × R → ℝ // (∀ i, w i ≠ 0 → 0 < q i) ∧ ∀ u, ∑ h, w (u,h) = 0})
        simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, score] using hg
  obtain ⟨D,hd,ht⟩ := res
  have e (t : T) : (t,(D t).2) = D t := Prod.ext (hd t).1.symm rfl
  refine ⟨fun t => (D t).2, fun t => ?_, fun s => ?_⟩
  · rw [e]
    exact (mem_filter.mp (hd t).2).2
  · obtain ⟨t,h⟩ := ht s
    exact ⟨t, by rw [e]; exact (ih _ _).mp h⟩

end PI8IProofPI8Bridge

namespace PI8IProofPI8Reduction
open Finset
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X]
abbrev Y (X : Type) := Finset (X × Bool)
abbrev F (X : Type) := X → Bool
abbrev Tab (X : Type) := Y X → F X → ℝ
abbrev fits (s : Y X) (h : F X) := ∀ z ∈ s, h z.1 = z.2
abbrev realS (H : Set (F X)) (s : Y X) := ∃ h ∈ H, fits s h
def W (H : Set (F X)) (k : ℕ) (w : Tab X) : Prop :=
  (∀ U h, 0 ≤ w U h) ∧ (∀ U, ∑ h, w U h = 1) ∧
  ∀ s, realS H s → (1:ℝ) ≤ ∑ U ∈ s.powerset.filter (fun U => U.card ≤ k),
    ∑ h, if fits s h then w U h else 0

variable {H : Set (F X)} {k : ℕ}
theorem half {w z : Tab X} (hw : W H k w) (hz : W H k z) :
    W H k (fun U h => (w U h + z U h) / 2) := by
  refine ⟨fun U h => by linarith [hw.1 U h, hz.1 U h], fun U => ?_, fun s hs => ?_⟩
  · rw [← Finset.sum_div, Finset.sum_add_distrib, hw.2.1, hz.2.1]
    norm_num
  · have split (U : Y X) (h : F X) :
        (if fits s h then (w U h + z U h) / 2 else 0) =
          ((if fits s h then w U h else 0) + (if fits s h then z U h else 0)) / 2 := by
      split_ifs <;> ring
    simp only [split, ← Finset.sum_div, Finset.sum_add_distrib]
    linarith only [hw.2.2 s hs, hz.2.2 s hs]

theorem maximal (nonempty : ∃ w, W H k w) :
    ∃ w, W H k w ∧ ∀ z, W H k z → ∀ U h, 0 < z U h → 0 < w U h := by
  let supp := fun w : Tab X => univ.filter fun i : Y X × F X => 0 < w i.1 i.2
  let P := fun n : ℕ => ∃ w, W H k w ∧ (supp w).card = n
  have ex : ∃ n, P n := by
    obtain ⟨v,hv⟩ := nonempty
    exact ⟨_,v,hv,rfl⟩
  have bound : ∀ n, P n → n ≤ Fintype.card (Y X × F X) := by
    rintro _ ⟨v,_,rfl⟩
    exact card_le_univ _
  let A := (range (Fintype.card (Y X × F X) + 1)).filter P
  have mem (n : ℕ) : n ∈ A ↔ P n := by
    simp only [A,mem_filter,mem_range]
    exact ⟨And.right, fun hn => ⟨Nat.lt_succ_of_le (bound n hn), hn⟩⟩
  have ne : A.Nonempty := ex.imp fun n hn => (mem n).mpr hn
  obtain ⟨n,hn,hm⟩ := Finset.exists_max_image A id ne
  obtain ⟨w,hw,eq⟩ := (mem n).mp hn
  refine ⟨w,hw,fun z hz U h hp => ?_⟩
  let v : Tab X := fun u g => (w u g + z u g) / 2
  have hv : W H k v := half hw hz
  have le : (supp v).card ≤ (supp w).card := by
    rw [eq]
    exact hm _ ((mem _).mpr ⟨v,hv,rfl⟩)
  have sub : supp w ⊆ supp v := by
    intro i hi
    have hi' : 0 < w i.1 i.2 := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change 0 < (w i.1 i.2 + z i.1 i.2) / 2
    linarith [hz.1 i.1 i.2]
  have hi : (U,h) ∈ supp v := mem_filter.mpr ⟨mem_univ _, by
    change 0 < (w U h + z U h) / 2
    linarith [hw.1 U h]⟩
  rw [← Finset.eq_of_subset_of_card_le sub le] at hi
  exact (mem_filter.mp hi).2



def PI8 : Prop := by
  classical
  exact ∀ a : ℕ, 0 < a → ∃ b : ℕ, 0 < b ∧
    ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d k : ℕ),
    0 < d → 0 < k → k ≤ a*d →
    (∀ U : Finset X, (∀ z : X → Bool, ∃ h ∈ H, ∀ x ∈ U, h x = z x) → U.card ≤ d) →
    let Y := Finset (X × Bool)
    let F := X → Bool
    let fit := fun (s : Y) (h : F) => ∀ z ∈ s, h z.1 = z.2
    let real := fun s : Y => ∃ h ∈ H, fit s h
    let W := fun w : Y → F → ℝ =>
      (∀ U h, 0 ≤ w U h) ∧ (∀ U, ∑ h, w U h = 1) ∧
      ∀ s, real s → (1:ℝ) ≤ ∑ U ∈ s.powerset.filter (fun U => U.card ≤ k),
        ∑ h, if fit s h then w U h else 0
    let goal := fun w : Y → F → ℝ =>
      ∃ r M : ℕ, k ≤ r ∧ r < M ∧ M ≤ b*d ∧
      let T := {U : Y // U.card = r ∧ real U}
      let I := T × F
      let S := {s : Y // M ≤ s.card ∧ real s}
      let L := fun s : S => ((s.val.card-k).choose (r-k) : ℝ) / 2^r
      let hit := fun (s : S) (i : I) => i.1.val ⊆ s.val ∧ fit s.val i.2
      let score := fun (q : I → ℝ) (s : S) => ∑ i, if hit s i then q i else 0
      ∃ q : I → ℝ,
        let fixed := fun s : S => ∃ t : T, ∀ h : F, 0 < q (t,h) → hit s (t,h)
        let mv := fun v : I → ℝ =>
          (∀ i, v i ≠ 0 → 0 < q i) ∧ ∀ t : T, ∑ h : F, v (t,h) = 0
        (∀ i, 0 ≤ q i) ∧ (∀ t : T, ∑ h : F, q (t,h) = 1) ∧
        (∀ i, 0 < q i → fit i.1.val i.2 ∧
          ∃ U ⊆ i.1.val, U.card ≤ k ∧ ∃ h, 0 < w U h ∧
            ∀ x, (∀ y : Bool, (x,y) ∉ i.1.val) → i.2 x = h x) ∧
        (∀ s, fixed s ∨ L s ≤ score q s) ∧
        ∀ t : T, ∀ B : Finset S,
          (∀ s ∈ B, ¬fixed s ∧ ∃ h, 0 < q (t,h) ∧ hit s (t,h)) →
          LinearIndependent ℝ (fun s : ↥B => fun v : {v : I → ℝ // mv v} => score v.val s.val) →
          (∑ s ∈ B, 1 / L s) ≤ 1
    (∃ w, W w) → ∃ w, W w ∧ goal w

def Lists : Prop := by
  classical
  exact ∀ a : ℕ, 0 < a → ∃ b : ℕ, 0 < b ∧
    ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d k : ℕ),
    0 < d → 0 < k → k ≤ a*d →
    (∀ U : Finset X, (∀ z : X → Bool, ∃ h ∈ H, ∀ x ∈ U, h x = z x) → U.card ≤ d) →
    let Y := Finset (X × Bool)
    let F := X → Bool
    let fit := fun (s : Y) (h : F) => ∀ z ∈ s, h z.1 = z.2
    let real := fun s : Y => ∃ h ∈ H, fit s h
    let W := fun w : Y → F → ℝ =>
      (∀ U h, 0 ≤ w U h) ∧ (∀ U, ∑ h, w U h = 1) ∧
      ∀ s, real s → (1:ℝ) ≤ ∑ U ∈ s.powerset.filter (fun U => U.card ≤ k),
        ∑ h, if fit s h then w U h else 0
    (∃ w, W w) →
    ∃ r M : ℕ, k ≤ r ∧ r < M ∧ M ≤ b*d ∧
      let T := {U : Y // U.card = r ∧ real U}
      let S := {s : Y // M ≤ s.card ∧ real s}
      ∃ D : T → F,
        (∀ t, fit t.val (D t) ∧ ∃ U ⊆ t.val, U.card ≤ k ∧
          ∃ h, (∃ w, W w ∧ 0 < w U h) ∧
            ∀ x, (∀ y : Bool, (x,y) ∉ t.val) → D t x = h x) ∧
        ∀ s : S, ∃ t, t.val ⊆ s.val ∧ fit s.val (D t)

set_option maxHeartbeats 1600000 in
theorem equiv : PI8 ↔ Lists := by
  constructor
  · intro pi a ha
    obtain ⟨b,hb,step⟩ := pi a ha
    refine ⟨b,hb,?_⟩
    intro X ix H d k hd hk hk' vc
    dsimp only
    intro feasible
    obtain ⟨w,hw,r,M,hr,hrm,hm,q,h0,h1,src,hc,hs⟩ := step X H d k hd hk hk' vc feasible
    let fit := fun (s : Y X) (h : F X) => ∀ z ∈ s, h z.1 = z.2
    let real := fun s : Y X => ∃ h ∈ H, fit s h
    let T := {U : Y X // U.card = r ∧ real U}
    let S := {s : Y X // M ≤ s.card ∧ real s}
    let L := fun s : S => ((s.val.card-k).choose (r-k) : ℝ) / 2^r
    have hl (s : S) : 0 < L s := by
      have hcard : r ≤ s.val.card := hrm.le.trans s.property.1
      apply div_pos _ (by positivity)
      exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hcard k)
    let hit := fun (s : S) (i : T × F X) => i.1.val ⊆ s.val ∧ fit s.val i.2
    obtain ⟨D,hD,hcov⟩ := PI8IProofPI8Bridge.chooseAll
      PI8IProofPI8Embedded.localRankRounding L hl hit q h0 h1 hc hs
    refine ⟨r,M,hr,hrm,hm,D,?_,hcov⟩
    intro t
    obtain ⟨hf,U,hu,ku,h,hp,he⟩ := src (t,D t) (hD t)
    exact ⟨hf,U,hu,ku,h,⟨w,hw,hp⟩,he⟩
  · intro lists a ha
    obtain ⟨b,hb,step⟩ := lists a ha
    refine ⟨b,hb,?_⟩
    intro X ix H d k hd hk hk' vc
    dsimp only
    intro feasible
    obtain ⟨r,M,hr,hrm,hm,D,hD,hcov⟩ := step X H d k hd hk hk' vc feasible
    obtain ⟨w,hw,hwmax⟩ := maximal (H:=H) (k:=k) feasible
    let fit := fun (s : Y X) (h : F X) => ∀ z ∈ s, h z.1 = z.2
    let real := fun s : Y X => ∃ h ∈ H, fit s h
    let T := {U : Y X // U.card = r ∧ real U}
    let S := {s : Y X // M ≤ s.card ∧ real s}
    let q : T × F X → ℝ := fun i => if i.2 = D i.1 then 1 else 0
    have pos (t : T) (g : F X) (hg : 0 < q (t,g)) : g = D t := by
      by_contra he
      simp [q,he] at hg
    have locked (s : S) : ∃ t : T, ∀ g : F X, 0 < q (t,g) →
        t.val ⊆ s.val ∧ fit s.val g := by
      obtain ⟨t,hsub,hfit⟩ := hcov s
      exact ⟨t,fun g hg => ⟨hsub,(pos t g hg).symm ▸ hfit⟩⟩
    refine ⟨w, hw, r, M, hr, hrm, hm, q, ?_, ?_, ?_, fun s => Or.inl (locked s), ?_⟩
    · intro i
      dsimp only [q]
      split <;> norm_num
    · intro t
      simp [q]
    · rintro ⟨t,g⟩ hg
      have eg := pos t g hg
      subst g
      obtain ⟨hf,U,hu,ku,h,⟨v,hv,hp⟩,he⟩ := hD t
      exact ⟨hf,U,hu,ku,h,hwmax v hv U h hp,he⟩
    · intro t B hB _
      have emp : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun s hs => (hB s hs).1 (locked s)
      rw [emp, Finset.sum_empty]
      norm_num

end
end PI8IProofPI8Reduction
namespace PI8IProofPI8Slack
open PI8IProofPI8Reduction Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] {H : Set (F X)} {k : ℕ}

def gain (w : Tab X) (s U : Y X) := ∑ g, if fits s g then w U g else 0
lemma gain_nn {w : Tab X} (hw : ∀ U g, 0 ≤ w U g) (s U : Y X) :
    0 ≤ gain w s U := by
  exact sum_nonneg fun g _ => by split <;> simp [hw]

/-- Replace every predictor that fails its own realizable message by
    a consistent one. Such an entry contributed zero to all supersamples. -/
theorem normalize {w : Tab X} (hw : W H k w) :
    ∃ z, W H k z ∧ ∀ s, realS H s → gain z s s = 1 := by
  have sel (s : Y X) : ∃ h : F X, realS H s → fits s h := by
    by_cases hs : realS H s
    · obtain ⟨h,_,hh⟩ := hs
      exact ⟨h,fun _ => hh⟩
    · exact ⟨fun _ => false, fun h => (hs h).elim⟩
  choose a ha using sel
  let f (U : Y X) (g : F X) := if fits U g then g else a U
  let z : Tab X := fun U h => ∑ g, if h = f U g then w U g else 0
  have eval (U : Y X) (P : F X → Prop) [DecidablePred P] :
      (∑ h, if P h then z U h else 0) = ∑ g, if P (f U g) then w U g else 0 := by
    have aux (h : F X) : (if P h then z U h else 0) = ∑ g, if P h then (if h = f U g then w U g else 0) else 0 := by
      by_cases hh : P h <;> simp [z,hh]
    simp only [aux]
    rw [sum_comm]
    apply sum_congr rfl
    intro g _
    rw [sum_eq_single (f U g)]
    · simp
    · intro h _ hn
      simp [hn]
    · simp
  refine ⟨z,⟨?_,?_,?_⟩,?_⟩
  · intro U h
    exact sum_nonneg fun g _ => by split <;> simp [hw.1]
  · intro U
    have hh := eval U (fun _ => True)
    simp only [ite_true] at hh
    exact hh.trans (hw.2.1 U)
  · intro s hs
    apply le_trans (hw.2.2 s hs)
    apply sum_le_sum
    intro U hu
    rw [eval U (fits s)]
    apply sum_le_sum
    intro g _
    by_cases hg : fits s g
    · have hf : fits U g := fun x hx => hg x (mem_powerset.mp (mem_filter.mp hu).1 hx)
      have eq : f U g = g := by unfold f; split; rfl; contradiction
      rw [eq]
    · rw [ite_eq_right hg]
      split <;> simp [hw.1]
  · intro s hs
    unfold gain
    rw [eval s (fits s)]
    have hf (g : F X) : fits s (f s g) := by
      unfold f
      split
      · assumption
      · exact ha s hs
    refine Eq.trans ?_ (hw.2.1 s)
    apply sum_congr rfl
    intro g _
    split
    · rfl
    next ne => exact False.elim (ne (hf g))

/-- One extra point makes the empty-message predictor freely prescribable. -/
theorem freeEmpty (ex : ∃ w, W H k w) (g : F X) :
    ∃ v, W H (k+1) v ∧ v ∅ g = 1 := by
  obtain ⟨w, hw⟩ := ex
  obtain ⟨z,hz,self⟩ := normalize hw
  let v : Tab X := fun U h => if U = ∅ then (if h = g then 1 else 0)
    else if U.card = k+1 then z ∅ h else z U h
  have nn : ∀ U h, 0 ≤ v U h := by
    intro U h
    unfold v
    split_ifs <;> simp [hz.1]
  have mass (U : Y X) : ∑ h, v U h = 1 := by
    by_cases e : U = ∅
    · simp [v,e]
    · by_cases c : U.card = k+1 <;> simp [v,e,c,hz.2.1]
  refine ⟨v,⟨nn,mass,?_⟩,by simp [v]⟩
  intro s hs
  let K (n : ℕ) := s.powerset.filter fun U => U.card ≤ n
  have mem (n : ℕ) (U : Y X) : U ∈ K n ↔ U ⊆ s ∧ U.card ≤ n := by simp [K]
  change 1 ≤ ∑ U ∈ K (k+1), gain v s U
  by_cases small : s.card ≤ k
  · have own : gain v s s = 1 := by
      by_cases es : s = ∅
      · subst s
        have fit0 (h : F X) : fits ∅ h := by simp [fits]
        simpa [gain,fit0] using mass ∅
      · have ne : s.card ≠ k+1 := by omega
        simpa [gain,v,es,ne] using self s hs
    exact le_trans own.ge (single_le_sum (f:=gain v s) (fun U _ => gain_nn nn s U)
      ((mem _ _).mpr ⟨Subset.rfl,by omega⟩))
  obtain ⟨t, ht, ct⟩ := exists_subset_card_eq (show k+1 ≤ s.card by omega)
  have nt : t ≠ ∅ := by intro e; simp [e] at ct
  let a (U : Y X) := if U = ∅ then t else U
  have sub (U : Y X) (hu : U ∈ K k) : a U ∈ K (k+1) := by
    obtain ⟨hu,cu⟩ := (mem _ _).mp hu
    apply (mem _ _).mpr
    unfold a
    split
    · exact ⟨ht,ct.le⟩
    · exact ⟨hu,by omega⟩
  have inj : Set.InjOn a (K k : Set (Y X)) := by
    intro U hu V hv eq
    have u := ((mem _ _).mp hu).2
    have v' := ((mem _ _).mp hv).2
    unfold a at eq
    have tu : t ≠ U := by intro e; rw [← e] at u; omega
    have tv : t ≠ V := by intro e; rw [← e] at v'; omega
    split_ifs at eq <;> grind
  have same (U : Y X) (hu : U ∈ K k) : gain v s (a U) = gain z s U := by
    by_cases e : U = ∅
    · simp [gain,a,v,e,nt,ct]
    · have ne : U.card ≠ k+1 := Nat.ne_of_lt (Nat.lt_succ_of_le ((mem _ _).mp hu).2)
      simp [gain,a,v,e,ne]
  calc
    (1:ℝ) ≤ ∑ U ∈ K k, gain z s U := hz.2.2 s hs
    _ = ∑ V ∈ (K k).image a, gain v s V := by
      rw [sum_image inj]
      exact sum_congr rfl fun U hu => (same U hu).symm
    _ ≤ ∑ V ∈ K (k+1), gain v s V :=
      sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr sub) (fun V _ _ => gain_nn nn s V)

end
end PI8IProofPI8Slack
namespace PI8IProofPI8Split
open PI8IProofPI8Reduction
open scoped Classical
noncomputable section

def Case (critical : Bool) : Prop :=
  ∀ a : ℕ, 0 < a → ∃ b : ℕ, 0 < b ∧
    ∀ (X : Type) [Fintype X] (H : Set (F X)) (d k : ℕ),
    0 < d → 0 < k → k ≤ a*d →
    (∀ U : Finset X, (∀ z : F X, ∃ h ∈ H, ∀ x ∈ U, h x = z x) → U.card ≤ d) →
    (∃ w, W H k w) →
    (critical = true → ¬∃ w, W H (k-1) w) →
    ∃ r M : ℕ, k ≤ r ∧ r < M ∧ M ≤ b*d ∧
      let T := {U : Y X // U.card = r ∧ realS H U}
      let S := {s : Y X // M ≤ s.card ∧ realS H s}
      ∃ D : T → F X,
        (∀ t, fits t.val (D t) ∧ (critical = true →
          ∃ U ⊆ t.val, U.card ≤ k ∧
          ∃ h, (∃ w, W H k w ∧ 0 < w U h) ∧
            ∀ x, (∀ y : Bool, (x,y) ∉ t.val) → D t x = h x)) ∧
        ∀ s : S, ∃ t, t.val ⊆ s.val ∧ fits s.val (D t)

abbrev Free := Case false
abbrev Boundary := Case true

set_option maxHeartbeats 1300000 in
theorem dichotomy : PI8 ↔ Free ∧ Boundary := by
  rw [PI8IProofPI8Reduction.equiv]
  constructor
  · intro sol
    have go (q : Bool) : Case q := by
      intro a ha
      obtain ⟨b,hb,step⟩ := sol a ha
      refine ⟨b,hb,?_⟩
      intro X ix H d k hd hk lim vc hw _
      obtain ⟨r,M,kr,rm,mb,D,legal,cov⟩ := step X H d k hd hk lim vc hw
      exact ⟨r,M,kr,rm,mb,D,fun t => ⟨(legal t).1,fun _ => (legal t).2⟩,cov⟩
    exact ⟨go false,go true⟩
  · rintro ⟨free,crit⟩ a ha
    obtain ⟨bf,hf,f⟩ := free a ha
    obtain ⟨bc,_,c⟩ := crit a ha
    refine ⟨max bf bc,lt_of_lt_of_le hf (le_max_left _ _),?_⟩
    intro X ix H d k hd hk lim vc
    dsimp only
    intro hw
    by_cases spare : ∃ w, W H (k-1) w
    · obtain ⟨r,M,kr,rm,mb,D,legal,cov⟩ := f X H d k hd hk lim vc hw (by simp)
      refine ⟨r,M,kr,rm,mb.trans (Nat.mul_le_mul_right _ (le_max_left _ _)),D,?_,cov⟩
      intro t
      obtain ⟨w,hw',one⟩ := PI8IProofPI8Slack.freeEmpty spare (D t)
      rw [Nat.sub_add_cancel hk] at hw'
      exact ⟨(legal t).1,∅,Finset.empty_subset _,by simp,D t,
        ⟨w,hw',by rw [one];norm_num⟩,fun _ _ => rfl⟩
    · obtain ⟨r,M,kr,rm,mb,D,legal,cov⟩ := c X H d k hd hk lim vc hw (fun _ => spare)
      exact ⟨r,M,kr,rm,mb.trans (Nat.mul_le_mul_right _ (le_max_right _ _)),D,
        fun t => ⟨(legal t).1,(legal t).2 rfl⟩,cov⟩

end
end PI8IProofPI8Split

set_option maxHeartbeats 1900000 in
theorem Conjectures.SampleCompression.LocalRankBudgetDichotomy : ((by
  classical
  exact ∀ a : ℕ, 0 < a → ∃ b : ℕ, 0 < b ∧
    ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d k : ℕ),
    0 < d → 0 < k → k ≤ a*d →
    (∀ U : Finset X, (∀ z : X → Bool, ∃ h ∈ H, ∀ x ∈ U, h x = z x) → U.card ≤ d) →
    let Y := Finset (X × Bool)
    let F := X → Bool
    let fit := fun (s : Y) (h : F) => ∀ z ∈ s, h z.1 = z.2
    let real := fun s : Y => ∃ h ∈ H, fit s h
    let W := fun w : Y → F → ℝ =>
      (∀ U h, 0 ≤ w U h) ∧ (∀ U, ∑ h, w U h = 1) ∧
      ∀ s, real s → (1:ℝ) ≤ ∑ U ∈ s.powerset.filter (fun U => U.card ≤ k),
        ∑ h, if fit s h then w U h else 0
    let goal := fun w : Y → F → ℝ =>
      ∃ r M : ℕ, k ≤ r ∧ r < M ∧ M ≤ b*d ∧
      let T := {U : Y // U.card = r ∧ real U}
      let I := T × F
      let S := {s : Y // M ≤ s.card ∧ real s}
      let L := fun s : S => ((s.val.card-k).choose (r-k) : ℝ) / 2^r
      let hit := fun (s : S) (i : I) => i.1.val ⊆ s.val ∧ fit s.val i.2
      let score := fun (q : I → ℝ) (s : S) => ∑ i, if hit s i then q i else 0
      ∃ q : I → ℝ,
        let fixed := fun s : S => ∃ t : T, ∀ h : F, 0 < q (t,h) → hit s (t,h)
        let mv := fun v : I → ℝ =>
          (∀ i, v i ≠ 0 → 0 < q i) ∧ ∀ t : T, ∑ h : F, v (t,h) = 0
        (∀ i, 0 ≤ q i) ∧ (∀ t : T, ∑ h : F, q (t,h) = 1) ∧
        (∀ i, 0 < q i → fit i.1.val i.2 ∧
          ∃ U ⊆ i.1.val, U.card ≤ k ∧ ∃ h, 0 < w U h ∧
            ∀ x, (∀ y : Bool, (x,y) ∉ i.1.val) → i.2 x = h x) ∧
        (∀ s, fixed s ∨ L s ≤ score q s) ∧
        ∀ t : T, ∀ B : Finset S,
          (∀ s ∈ B, ¬fixed s ∧ ∃ h, 0 < q (t,h) ∧ hit s (t,h)) →
          LinearIndependent ℝ (fun s : ↥B => fun v : {v : I → ℝ // mv v} => score v.val s.val) →
          (∑ s ∈ B, 1 / L s) ≤ 1
    (∃ w, W w) → ∃ w, W w ∧ goal w) ↔ ((by
  classical
  exact ∀ a : ℕ, 0 < a → ∃ b : ℕ, 0 < b ∧
    ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d k : ℕ),
    0 < d → 0 < k → k ≤ a*d →
    (∀ U : Finset X, (∀ z : X → Bool, ∃ h ∈ H, ∀ x ∈ U, h x = z x) → U.card ≤ d) →
    let Y := Finset (X × Bool)
    let F := X → Bool
    let fit := fun (s : Y) (h : F) => ∀ z ∈ s, h z.1 = z.2
    let real := fun s : Y => ∃ h ∈ H, fit s h
    let W := fun (k : ℕ) (w : Y → F → ℝ) =>
      (∀ U h, 0 ≤ w U h) ∧ (∀ U, ∑ h, w U h = 1) ∧
      ∀ s, real s → (1:ℝ) ≤ ∑ U ∈ s.powerset.filter (fun U => U.card ≤ k),
        ∑ h, if fit s h then w U h else 0
    (∃ w, W k w) →
    ∃ r M : ℕ, k ≤ r ∧ r < M ∧ M ≤ b*d ∧
      let T := {U : Y // U.card = r ∧ real U}
      let S := {s : Y // M ≤ s.card ∧ real s}
      ∃ D : T → F,
        (∀ t, fit t.val (D t)) ∧
        ∀ s : S, ∃ t, t.val ⊆ s.val ∧ fit s.val (D t)) ∧ (by
  classical
  exact ∀ a : ℕ, 0 < a → ∃ b : ℕ, 0 < b ∧
    ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (d k : ℕ),
    0 < d → 0 < k → k ≤ a*d →
    (∀ U : Finset X, (∀ z : X → Bool, ∃ h ∈ H, ∀ x ∈ U, h x = z x) → U.card ≤ d) →
    let Y := Finset (X × Bool)
    let F := X → Bool
    let fit := fun (s : Y) (h : F) => ∀ z ∈ s, h z.1 = z.2
    let real := fun s : Y => ∃ h ∈ H, fit s h
    let W := fun (k : ℕ) (w : Y → F → ℝ) =>
      (∀ U h, 0 ≤ w U h) ∧ (∀ U, ∑ h, w U h = 1) ∧
      ∀ s, real s → (1:ℝ) ≤ ∑ U ∈ s.powerset.filter (fun U => U.card ≤ k),
        ∑ h, if fit s h then w U h else 0
    (∃ w, W k w) → (¬ ∃ w, W (k-1) w) →
    ∃ r M : ℕ, k ≤ r ∧ r < M ∧ M ≤ b*d ∧
      let T := {U : Y // U.card = r ∧ real U}
      let S := {s : Y // M ≤ s.card ∧ real s}
      ∃ D : T → F,
        (∀ t, fit t.val (D t) ∧ ∃ U ⊆ t.val, U.card ≤ k ∧
          ∃ h, (∃ w, W k w ∧ 0 < w U h) ∧
            ∀ x, (∀ y : Bool, (x,y) ∉ t.val) → D t x = h x) ∧
        ∀ s : S, ∃ t, t.val ⊆ s.val ∧ fit s.val (D t)))) := by
  classical
  have hd := PI8IProofPI8Split.dichotomy
  simp only [PI8IProofPI8Split.Free, PI8IProofPI8Split.Boundary, PI8IProofPI8Split.Case, Bool.false_eq_true,
    false_implies, true_implies, and_true] at hd
  exact hd
