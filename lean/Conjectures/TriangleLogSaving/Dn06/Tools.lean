import Conjectures.TriangleLogSaving.Dn06.Source
import Conjectures.TriangleLogSaving.Dn06.Sieve
import Conjectures.TriangleLogSaving.Dn06.Mate

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

lemma drop_forced {j i d : ℕ} {keys : List ℕ} (hi : i < 3) (hd : d ∈ Icc 1 D)
    (he : d ∣ cell j i) (hp : hits d keys)
    (rest : ∀ l ∈ keys, l = j ∨ forces l) : forces j := by
  intro S T hs ht h hj
  obtain ⟨l,hl,hne,s,hs',hdiv⟩ := mate hs ht h hj hi hd he
  have hla := ForkCert.active hs ht hl
  exact ((rest l (hp l hla s hs' hdiv)).resolve_left hne) S T hs ht h hl

lemma list_cover {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (h : P x) (hs : ∀ y ∈ xs, P y) : ∀ y ∈ x::xs, P y := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|h'
  · exact h
  · exact hs y h'

lemma list_nil {α : Type} {P : α → Prop} : ∀ y ∈ ([] : List α), P y :=
  fun _ h => (List.not_mem_nil h).elim

end JDN
end
