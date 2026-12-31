import Conjectures.TriangleLogSaving.Lp03.Band

open Finset


open Finset
namespace BandProof

def mkQ (B : Fin 18 → Finset ℕ) (pin : Fin 8 → Fin 18 → Bool) (i : Fin 8) : Finset ℕ :=
  (univ.filter fun a => pin i a = true).biUnion B

abbrev active (pin : Fin 8 → Fin 18 → Bool) (u : Finset (Fin 8)) (a : Fin 18) : Prop :=
  Odd (u.filter fun i => pin i a = true).card

theorem xorCover (A Z : Finset ℕ) (B : Fin 18 → Finset ℕ) (pin : Fin 8 → Fin 18 → Bool)
    (hd : ∀ a b, a ≠ b → Disjoint (B a) (B b)) (ha : ∀ i, B i ⊆ A)
    (hc : (∑ i, (B i).card) ≤ 1900) (hz : (∑ i, (B i ∩ Z).card) = 12)
    (hp : ∀ a, ∃ i, pin i a = true) :
    let Q := mkQ B pin
    let V := univ.biUnion Q
    V = univ.biUnion B ∧ V ⊆ A ∧ V.card ≤ 1900 ∧ (V ∩ Z).card = 12 ∧
      ∀ u : Finset (Fin 8), (V.filter fun j => Odd (u.filter fun i => j ∈ Q i).card) =
        (univ.filter (active pin u)).biUnion B := by
  intro Q V
  have hv : V = univ.biUnion B := by
    ext x
    constructor
    · intro h
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
      obtain ⟨a, _, hx⟩ := mem_biUnion.mp hi
      exact mem_biUnion.mpr ⟨a, mem_univ _, hx⟩
    · intro h
      obtain ⟨a, _, hx⟩ := mem_biUnion.mp h
      obtain ⟨i, hi⟩ := hp a
      exact mem_biUnion.mpr ⟨i, mem_univ _,
        mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, hi⟩, hx⟩⟩
  refine ⟨hv, ?_, ?_, ?_, ?_⟩
  · rw [hv]
    intro x hx
    obtain ⟨a, _, h⟩ := mem_biUnion.mp hx
    exact ha a h
  · rw [hv]
    exact card_biUnion_le.trans hc
  · have hm : V ∩ Z = univ.biUnion (fun i => B i ∩ Z) := by
      rw [hv]
      ext x
      simp [← exists_and_right]
    rw [hm, card_biUnion]
    · exact hz
    · intro i _ j _ hne
      exact (hd i j hne).mono inter_subset_left inter_subset_left
  · intro u
    ext x
    have ht (a : Fin 18) (hx : x ∈ B a) :
        (u.filter fun i => x ∈ Q i) = (u.filter fun i => pin i a = true) := by
      apply filter_congr
      intro i _
      constructor
      · intro h
        obtain ⟨b, hb, hxb⟩ := mem_biUnion.mp h
        have he : b = a := by
          by_contra hne
          exact disjoint_left.mp (hd b a hne) hxb hx
        exact he ▸ (mem_filter.mp hb).2
      · intro h
        exact mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, h⟩, hx⟩
    rw [mem_filter, hv, mem_biUnion, mem_biUnion]
    constructor
    · rintro ⟨⟨a, ha', hx⟩, ho⟩
      rw [ht a hx] at ho
      exact ⟨a, mem_filter.mpr ⟨ha', ho⟩, hx⟩
    · rintro ⟨a, ha', hx⟩
      rw [ht a hx]
      exact ⟨⟨a, mem_univ _, hx⟩, (mem_filter.mp ha').2⟩

end BandProof

open Finset
namespace BandProof
def wiring (i : Fin 8) (a : Atom) : Bool :=
  ((([65,1,66,2,132,4,136,8,208,16,224,32,64,64,128,128,192,192] : List ℕ)[a.val]?.getD 0) / 2^i.val) % 2 == 1

def polarity (u : Finset (Fin 8)) (a : Atom) : Bool :=
  let mask := ∑ i ∈ u, (2 : ℕ)^i.val
  let book : ℕ := 2839230130237293000911638435007574945888214309625736172306514968580256168795318710837183464831481338734226005854518177276126287828645461017778188640776135582910216267183723789489553814841078770239095879894744620796965056369605731008972807956546824939719097365154235549221503000844081282375507760728604217107311518940113921342190008546339121903594704097441538435446796332223402843579452846456840233311663370645680256836272365452495571507974437167692857297970237148003045866565116014412650360998020401178004683120734849644882687343924046138418712386973968945890213985271905608744168359656348595401658729348721671649153998878632537916904116038549089391785189558307206162545402100184768734923072273714390769809994282071886641153005128006624475531945486300467576245882538112021727611859638438748408398746309891072371408568623522923022791472531981005080223531820055159439801475037865710383170637467877348273384256078447085168550538332145401190929990203321503636073871570581048567564502413979699597118089388717058413532273512180496371861998107674134308702539769717208402502618764372233560294684714827816576389714019577203227957922972228529536482160789355546896562502134446594881340552078636591943305933939030446116274587068189730551763625659120400918455496510644520820244804642450290944719904760016672741393538172473738076788427522124809287308070575347819754771638472785469957953374602956374016
  ((book / 2 ^ (18*mask+a.val)) % 2) == 1

def spin (b : Bool) : ℤ := if b then 1 else -1

theorem wiring_covers : ∀ a : Atom, ∃ i, wiring i a = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
theorem wiring_balance : ∀ u : Finset (Fin 8), u ≠ ∅ →
    let hits := univ.filter (active wiring u)
    (∀ h : Fin 4, (∑ a ∈ hits, spin (polarity u a) * ports a h) = 0) ∧
    ((∑ a ∈ hits, spin (polarity u a) * mass a) = 2 ∨
     (∑ a ∈ hits, spin (polarity u a) * mass a) = 4) := by
  decide +kernel
end BandProof

namespace BandProof

theorem rowAdd {s t : Finset ℕ} (hs : s ⊆ A) (ht : t ⊆ A) (hd : Disjoint s t)
    (P : ℕ → Prop) [DecidablePred P] :
    ((rows (s ∪ t)).filter P).card =
      ((rows s).filter P).card + ((rows t).filter P).card := by
  have hx : Disjoint (rows s) (rows t) := by
    refine disjoint_left.mpr ?_
    intro z u v
    obtain ⟨x,hx,xz⟩ := mem_biUnion.mp u
    obtain ⟨y,hy,yz⟩ := mem_biUnion.mp v
    obtain ⟨i,_,rfl⟩ := mem_image.mp xz
    obtain ⟨j,_,e⟩ := mem_image.mp yz
    have e' := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_left_cancel e)
    have e'' := congrArg (fun n : ℕ => n % k) e'
    have xl := mem_range.mp (mem_filter.mp (hs hx)).1
    have yl := mem_range.mp (mem_filter.mp (ht hy)).1
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt xl,Nat.mod_eq_of_lt yl] at e''
    exact disjoint_left.mp hd hx (e'' ▸ hy)
  have u : rows (s ∪ t) = rows s ∪ rows t := by exact union_biUnion
  rw [u,filter_union,card_union_of_disjoint
    (Disjoint.mono (filter_subset P _) (filter_subset P _) hx)]

end BandProof
