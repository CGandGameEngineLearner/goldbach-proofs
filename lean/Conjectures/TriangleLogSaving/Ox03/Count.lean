import Conjectures.TriangleLogSaving.Ox03.Config
namespace OX3
open F Finset
open scoped Classical
noncomputable section

private def firstSet := ((p17 ×ˢ p22).filter fun x =>
  ¬ (x.1 = 1856 ∧ (x.2 = 3085 ∨ x.2 = 3095))).filter fun x => x.1 = 1848
private def tailSet (P : ℕ → Prop) [DecidablePred P] :=
  (p23 ×ˢ p25).filter fun x =>
    (x.1 ≠ 3419 ∧ x.2 ∈ ({4220,4222,4224,4226} : Finset ℕ)) ∧ P (if x.1 = 4478 then 1 else 3)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private lemma smallTables : 4 ∈ stages ∧ firstSet.card = 34 ∧
    (tailSet (fun _ => True)).card = 96 ∧ (tailSet (fun n => n = 1)).card = 4 ∧
    (tailSet (fun n => n = 3)).card = 92 := by decide +kernel

def byCaseSpec := ∀ {k q}, k ∈ stages → q ∈ stocks →
    let H := couple k ∪ dry q
    ((modes (B ∪ H) 4).Nonempty ↔ 10 ≤ (quads (B ∪ H)).card) ∧
    ((quads (B ∪ H)).card = 10 ↔ k = 4 ∧ tenShape q) ∧
    ((quads (B ∪ H)).card = 10 → (modes (B ∪ H) 4).card = if unitShape q then 1 else 3)

private lemma joined {H : Cuts} {k : ℕ} {q : State}
    (a : act H = couple k) (b : H \ act H = dry q) : couple k ∪ dry q = H := by
  rw [← a,← b]
  ext U
  simp only [mem_union,mem_sdiff]
  have h : U ∈ act H → U ∈ H := fun hh => (mem_filter.mp hh).1
  tauto

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
private lemma total (hc : byCaseSpec) (P : ℕ → Prop) [DecidablePred P] :
    (atTen.filter fun H => P (modes (B ∪ H) 4).card).card = 34 * (tailSet P).card := by
  let Q := firstSet ×ˢ tailSet P
  have eq (q : State) : q ∈ Q ↔
      q ∈ stocks ∧ tenShape q ∧ P (if unitShape q then 1 else 3) := by
    simp only [Q,firstSet,tailSet,stocks,mem_product,mem_filter,tenShape,unitShape]
    exact ⟨fun z => ⟨⟨z.1.1,z.2.1⟩,⟨z.1.2,z.2.2.1⟩,z.2.2.2⟩,
      fun z => ⟨⟨z.1.1,z.2.1.1⟩,z.1.2,z.2.1.2,z.2.2⟩⟩
  have num : Q.card = 34 * (tailSet P).card := by
    rw [show Q = firstSet ×ˢ tailSet P from rfl,card_product,smallTables.2.1]
  have hk : 4 ∈ stages := smallTables.1
  refine Eq.trans (Eq.symm ?_) num
  refine card_bij (fun q _ => couple 4 ∪ dry q) ?_ ?_ ?_
  · intro q hq
    obtain ⟨s,t,u⟩ := (eq q).mp hq
    have e := (hc hk s).2.1.mpr ⟨rfl,t⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(lower hk s).1,e⟩,by rw [(hc hk s).2.2 e]; exact u⟩
  · intro p hp q hq e
    have sp := ((eq p).mp hp).1
    have sq := ((eq q).mp hq).1
    apply dry_inj sp sq
    rw [← (lower hk sp).2.2,← (lower hk sq).2.2,e]
  · intro H hH
    obtain ⟨ht,hp⟩ := mem_filter.mp hH
    obtain ⟨hf,hN⟩ := mem_filter.mp ht
    obtain ⟨k,hk',q,hq,a,b⟩ := upper hf
    have e := joined a b
    rw [← e] at hN hp
    obtain ⟨rfl,t⟩ := (hc hk' hq).2.1.mp hN
    rw [(hc hk' hq).2.2 hN] at hp
    exact ⟨q,(eq q).mpr ⟨hq,t,hp⟩,e⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
lemma tally (hc : byCaseSpec) :
    (∀ H ∈ family, (modes (B ∪ H) 4).Nonempty ↔ 10 ≤ (quads (B ∪ H)).card) ∧
    atTen.card = 3264 ∧ (atTen.filter fun H => (modes (B ∪ H) 4).card = 1).card = 136 ∧
    (atTen.filter fun H => (modes (B ∪ H) 4).card = 3).card = 3128 := by
  obtain ⟨_,_,a,b,c⟩ := smallTables
  refine ⟨?_,?_,?_,?_⟩
  · intro H hh
    obtain ⟨k,hk,q,hq,u,v⟩ := upper hh
    rw [← joined u v]
    exact (hc hk hq).1
  · have e := total hc (fun _ => True)
    rw [filter_true,a] at e
    exact e
  · have e := total hc (fun n => n = 1)
    rw [b] at e
    exact e
  · have e := total hc (fun n => n = 3)
    rw [c] at e
    exact e
end
end OX3
