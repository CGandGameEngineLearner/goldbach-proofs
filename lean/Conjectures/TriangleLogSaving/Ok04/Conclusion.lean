import Conjectures.TriangleLogSaving.Ok04.Coverage
import Conjectures.TriangleLogSaving.Ok04.Detection
import Conjectures.TriangleLogSaving.Ok04.Extend
import Conjectures.TriangleLogSaving.Ok04.Forbid
import Conjectures.TriangleLogSaving.Ok04.Four

namespace Summit.OK4
open Finset

/- Padding may cover an erased row. Complete the erasures outside the
   triple to two labels, so the minor test always uses distinct labels. -/
private theorem outside {E T : Finset ℕ} (he : E ∈ I.powersetCard 2) (tc : T.card = 3) :
    ∃ x y : ℕ, x ∈ I ∧ y ∈ I ∧ x ≠ y ∧ x ∉ T ∧ y ∉ T ∧ E \ T ⊆ ({x,y} : Finset ℕ) := by
  obtain ⟨es,ec⟩ := mem_powersetCard.mp he
  have room : 2 ≤ (I \ T).card := by
    have h := card_le_card_sdiff_add_card (s:=I) (t:=T)
    have : I.card = 176 := by simp [I]
    omega
  have sub : E \ T ⊆ I \ T := fun z hz =>
    mem_sdiff.mpr ⟨es (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
  obtain ⟨U,extendE,us,uc⟩ := exists_subsuperset_card_eq sub
    ((card_le_card (sdiff_subset : E \ T ⊆ E)).trans ec.le) room
  obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp uc
  obtain ⟨hx,xx⟩ := mem_sdiff.mp (us (show x ∈ ({x,y} : Finset ℕ) by simp))
  obtain ⟨hy,yy⟩ := mem_sdiff.mp (us (show y ∈ ({x,y} : Finset ℕ) by simp))
  exact ⟨x,y,hx,hy,xy,xx,yy,extendE⟩

theorem lower (all : segment 0 30976) {E : Finset ℕ} {m : ℕ}
    (he : E ∈ I.powersetCard 2) (h : Collision E m) :
    (if E ∈ special then 3 else 4 : ℕ) ≤ m := by
  by_contra! bad
  have hm : m ≤ 3 := by split at bad <;> omega
  obtain ⟨F,d,hsub,card,meet,⟨i,hi,hne⟩,zero⟩ := shape h
  obtain ⟨a,b,c,ab,bc,cl,mab,mac,mbc,ft,risk⟩ :=
    extend (hsub.trans sdiff_subset) (by omega) meet
  let T : Finset ℕ := {a,b,c}
  have tc : T.card = 3 := by simp [T,ab.ne,bc.ne,(ab.trans bc).ne]
  obtain ⟨x,y,hx,hy,xy,xx,yy,es⟩ := outside he tc
  have avoid (r : risky a b c = true) : ({x,y} : Finset ℕ) ∉ special := by
    have fc := risk r
    have eq : F = T := eq_of_subset_of_card_le ft (by rw [fc]; exact tc.le)
    have ep : E ⊆ ({x,y} : Finset ℕ) := by
      intro z hz
      apply es
      refine mem_sdiff.mpr ⟨hz,fun ht => ?_⟩
      exact (mem_sdiff.mp (hsub (eq.symm ▸ ht))).2 hz
    have pair : E = ({x,y} : Finset ℕ) := eq_of_subset_of_card_le ep
      (by rw [(mem_powersetCard.mp he).2]; simp [xy])
    intro s
    have : E ∈ special := pair.symm ▸ s
    rw [ite_eq_left this] at bad
    omega
  have nz := detects ab bc cl (mem_range.mp hx) (mem_range.mp hy) xy xx yy avoid
    (all_cross all ab bc cl mab mac mbc)
  apply hne
  refine forbid ab bc cl hx hy xy xx yy nz ?_ i hi
  intro j hj hj'
  have nj : j ∉ T ∪ ({x,y} : Finset ℕ) := by
    simpa only [T,mem_union,mem_insert,mem_singleton,or_assoc] using hj'
  have jt : j ∉ T := fun h => nj (mem_union_left _ h)
  exact zero j hj (fun ej => nj (mem_union_right _ (es (mem_sdiff.mpr ⟨ej,jt⟩))))
    (fun fj => jt (ft fj))

theorem solve (all : segment 0 30976) {E : Finset ℕ} (he : E ∈ I.powersetCard 2) :
    let k := if E ∈ special then 3 else 4
    Collision E k ∧ ∀ m : ℕ, Collision E m → k ≤ m := by
  refine ⟨?_,fun _ h => lower all he h⟩
  suffices ∃ m : ℕ, m ≤ (if E ∈ special then 3 else 4) ∧ Collision E m by
    obtain ⟨m,hm,h⟩ := this
    exact (Nat.le_antisymm hm (lower all he h)) ▸ h
  split
  next s =>
    obtain ⟨F,w,d,fc,pos,ne,b,z⟩ := exceptional s
    rw [← fc]
    exact build_collision pos ne b z
  next =>
    obtain ⟨F,w,hf,dis,pos,b⟩ := four_available he
    obtain ⟨d,ne,z⟩ := dimension_witness he hf dis
    rw [← (mem_powersetCard.mp hf).2]
    exact build_collision pos ne b z

end Summit.OK4
