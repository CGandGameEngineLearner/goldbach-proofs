import Conjectures.Goldbach.DswStepGammaProgression.GPTransport
import Conjectures.Goldbach.DswStepGammaProgression.GPSymbols
import Conjectures.Goldbach.DswStepGammaProgression.GPImages
-- Adapted from DswStepPerturbedSawinSum/Images by @xiao-qiu-qiu 10423e4295.

/- NuclearCubeBridge -/
section
open GammaDwork Finset GpFruit.Rank.Tate GpFruit.Thin.Ordered
open GpFruit.Fiber.Koszul (parity)
open scoped Classical
noncomputable section
namespace GpFruit.Nuclear.Cube.Bridge

variable {A B J K : Type} [Fintype A] [Fintype B] [Field K]
    {p : ℕ} [Fact p.Prime] {side : Bool} {t k H h : ℕ}

abbrev Rest (j : J) := {i : J // i ≠ j}

def inclusion (j : J) : Rest j ↪ J := ⟨Subtype.val,Subtype.val_injective⟩

def restrict {E : ℕ → Finset B} (D : Model.Arrows E K J) (j : J) :
    Model.Arrows E K (Rest j) := ⟨D.unit,fun t i => D.column t i.val⟩

abbrev Letters (B A : Type) [Fintype B] (t : ℕ) :=
  (A → Model.Letter (Sigil.shelves B) t) × Rank.Line.Mon B

abbrev measure (B A : Type) [Fintype B] [Fintype A] (t : ℕ) : Letters B A t → ℕ :=
  Sigil.measure B A t

def heights (B A : Type) [Fintype B] [Fintype A] : Heights (Letters B A) where
  h := measure B A
  finite t h := by
    let _ := Model.alphabet (Sigil.shelves B) t
    exact (word_finite (J := Option B)
      (Model.weight (Sigil.shelves B) (A := A) t) (h+1)).subset
      fun _ hx => Nat.lt_succ_of_le hx

variable [Fintype J] [LinearOrder J] {C : Data p J (Letters B A)}
    (A₀ : Integral C (heights B A)) (φ : padicValSubring p →+* K)
    (D : Model.Arrows (Sigil.shelves B) K J) (β : J → K)

def arrow (t : ℕ) (i : J) :
    Lattice p (Letters B A (t+1)) →ₗ[padicValSubring p] Lattice p (Letters B A t) :=
  Bounded.integral ((heights B A).finite t) (A₀.edge t i)

lemma arrow_eq (t : ℕ) (i : J)
    {L : Lattice p (Letters B A (t+1)) →ₗ[padicValSubring p] Lattice p (Letters B A t)}
    (he : C.D t i = Rank.Tate.extend L) : arrow A₀ t i = L := by
  apply Rank.Tate.linear_test
  intro x
  ext y
  rw [arrow,unitVec,Bounded.entry,he,Rank.Tate.extend_matrix]

def Agree (H : ℕ) : Prop :=
  ∀ t ≤ Fintype.card B, ∀ (i : J) (x : Letters B A (t+1)),
    measure B A (t+1) x ≤ H →
    Model.Vanishes (Sigil.shelves B) t
      (Sigil.portion φ (measure B A t) (measure B A (t+1) x)
        (arrow A₀ t i (unitVec (padicValSubring p) x)) -
       Model.edge (Sigil.shelves B) D β A t i (unitVec K x))

def ExactAt (A : Type) [Fintype A] (side : Bool) (H : ℕ) : Prop :=
  ∀ (j : J) (h : ℕ), h ≤ H →
    Model.Exact (Sigil.shelves B) (restrict D j) (fun i : Rest j => β i.val) A (bottom side) h

lemma card_rest (hc : Fintype.card J = Fintype.card B + 1) (j : J) :
    Fintype.card (Rest j) = Fintype.card B := by
  have he : Fintype.card (Rest j) = (univ.erase j).card :=
    Fintype.card_of_subtype _ (by intro i; simp)
  rw [he,card_erase_of_mem (mem_univ _),card_univ,hc,Nat.add_sub_cancel]

omit [Fintype J] [LinearOrder J] in
lemma correct_restrict {D : Model.Arrows (Sigil.shelves B) K J} {a : B → K} {s : B → Kˣ}
    {ι : J ↪ Option B} (hc : Model.Correct (Sigil.shelves B) a s ι D) (j : J) :
    Model.Correct (Sigil.shelves B) a s ((inclusion j).trans ι) (restrict D j) :=
  fun t ht => ⟨(hc t ht).1,fun i => (hc t ht).2 i.val⟩

section Index

variable (side : Bool) (j : J) (M : Finset (Rest j))

def old : Finset J :=
  if side then insert j (M.map (inclusion j)) else M.map (inclusion j)

omit [Fintype J] [LinearOrder J] in
lemma absent : j ∉ M.map (inclusion j) := by
  intro h
  obtain ⟨i,_,hi⟩ := mem_map.mp h
  exact i.property hi

omit [Fintype J] [LinearOrder J] in
lemma mem_map_iff (i : Rest j) : i.val ∈ M.map (inclusion j) ↔ i ∈ M := by
  exact Finset.mem_map' (inclusion j)

omit [Fintype J] in
lemma mem_old (i : Rest j) : i.val ∈ old side j M ↔ i ∈ M := by
  cases side
  · exact mem_map_iff j M i
  · rw [old,ite_eq_left rfl,mem_insert,or_iff_right i.property,mem_map_iff]

omit [Fintype J] in
lemma old_card : (old side j M).card = bottom side + M.card := by
  cases side
  · simp [old,bottom]
  · rw [old,ite_eq_left rfl,card_insert_of_notMem (absent j M),card_map,bottom,ite_eq_left rfl,add_comm]

omit [Fintype J] in
lemma old_insert (i : Rest j) :
    old side j (insert i M) = insert i.val (old side j M) := by
  cases side
  · exact map_insert (inclusion j) i M
  · simp only [old,ite_true,map_insert]
    exact insert_comm _ _ _

def cell (hm : M.card = k) : Slice J side (bottom side+k) :=
  ⟨(j,⟨old side j M,by rw [old_card,hm]⟩),by
    cases side
    · exact absent j M
    · exact mem_insert_self _ _⟩

def trim (j : J) (I : Finset J) : Finset (Rest j) :=
  univ.filter fun i => i.val ∈ I

lemma trim_old : trim j (old side j M) = M := by
  ext i
  simp only [trim,mem_filter,mem_univ,true_and,mem_old]

lemma old_trim (u : Slice J side (bottom side+k)) :
    old side u.val.1 (trim u.val.1 u.val.2.val) = u.val.2.val := by
  ext i
  by_cases he : i = u.val.1
  · subst i
    cases side
    · exact iff_of_false (absent _ _) u.property
    · exact iff_of_true (mem_insert_self _ _) u.property
  change (⟨i,he⟩ : Rest u.val.1).val ∈ old side _ _ ↔ _
  rw [mem_old,trim,mem_filter,and_iff_right (mem_univ _)]

lemma trim_card (u : Slice J side (bottom side+k)) :
    (trim u.val.1 u.val.2.val).card = k := by
  suffices bottom side + (trim u.val.1 u.val.2.val).card = bottom side + k from Nat.add_left_cancel this
  rw [← old_card,old_trim,u.val.2.property]

lemma cell_trim (u : Slice J side (bottom side+k)) :
    cell side u.val.1 (trim u.val.1 u.val.2.val) (trim_card side u) = u :=
  Subtype.ext (Prod.ext rfl (Subtype.ext (old_trim side u)))

def sign (K : Type) [Field K] (side : Bool) (j : J) (M : Finset (Rest j)) :=
  if side then Delete.twist K j (M.map (inclusion j)) else 1

omit [Fintype J] in
lemma sign_square : sign K side j M * sign K side j M = 1 := by
  cases side
  · exact one_mul _
  · exact Delete.twist_square _ _

omit [Fintype J] in
lemma parity_rest (i : Rest j) :
    parity K i.val (M.map (inclusion j)) = parity K i M := by
  rw [parity,parity,filter_map,card_map]
  rfl

omit [Fintype J] in
lemma sign_edge (i : Rest j) (hi : i ∉ M) :
    sign K side j M * parity K i.val (old side j M) =
      parity K i M * sign K side j (insert i M) := by
  rw [← parity_rest j M i]
  cases side
  · simp [sign,old]
  · simp only [sign,old,ite_true,map_insert]
    exact Delete.twist_edge j _ (absent j M) i.val ((mem_map_iff j M i).not.mpr hi)

end Index


open GpFruit.Thin.Ordered.Slices

abbrev Stratum (B A J : Type) [Fintype A] [Fintype B] [Fintype J] [LinearOrder J]
    (s : Bool) (t H h : ℕ) :=
  ↥(level ((heights B A).initial J s t H).weight h)

abbrev Layer (B A J K : Type) [Fintype A] [Fintype B] [Fintype J] [LinearOrder J]
    (s : Bool) (t H h : ℕ) := Stratum B A J s t H h → K

abbrev Chains (B A J K : Type) [Fintype B] [Zero K] (s : Bool) (k : ℕ) :=
  ∀ j : J, Model.Chain (Sigil.shelves B) A (Rest j) K (bottom s) k

lemma atom_height (a : Stratum B A J side t H h) :
    measure B A t a.val.val.2 = h := (mem_filter.mp a.property).2

def point (u : Slice J side t) (x : Letters B A t) (hx : measure B A t x = h)
    (hh : h ≤ H) : Stratum B A J side t H h :=
  ⟨⟨(u,x),(((heights B A).initial J side t H).mem _).mpr (hx.le.trans hh)⟩,
    mem_filter.mpr ⟨mem_univ _,hx⟩⟩

lemma point_eta (a : Stratum B A J side t H h) (hh : h ≤ H) :
    point a.val.val.1 a.val.val.2 (atom_height a) hh = a := rfl

def pick (u : Slice J side t) (v : Layer B A J K side t H h) :
    Model.Dict (Sigil.shelves B) A K t :=
  ∑ a : Stratum B A J side t H h,
    v a • if u = a.val.val.1 then unitVec K a.val.val.2 else 0

lemma pick_apply (u : Slice J side t) (v : Layer B A J K side t H h)
    (x : Letters B A t) (hx : measure B A t x = h) (hh : h ≤ H) :
    pick u v x = v (point u x hx hh) := by
  rw [pick,Finsupp.finsetSum_apply,sum_eq_single_of_mem (point u x hx hh) (mem_univ _)]
  · simp [point,unitVec]
  intro a _ ha
  split
  · rename_i hu
    have hne : a.val.val.2 ≠ x := fun he => ha (Subtype.ext (Subtype.ext (Prod.ext hu.symm he)))
    rw [Finsupp.smul_apply,unitVec,Finsupp.single_eq_of_ne hne.symm,smul_zero]
  rw [smul_zero,Finsupp.zero_apply]

lemma pick_pure (u : Slice J side t) (v : Layer B A J K side t H h) :
    Model.Pure (Model.weight (Sigil.shelves B) t) h (pick u v) := by
  intro x hx
  by_contra hn
  apply hx
  rw [pick,Finsupp.finsetSum_apply]
  apply sum_eq_zero
  intro a _
  split
  · have hne : x ≠ a.val.val.2 := fun he => hn (he.symm ▸ atom_height a)
    rw [Finsupp.smul_apply,unitVec,Finsupp.single_eq_of_ne hne,smul_zero]
  rw [smul_zero,Finsupp.zero_apply]

lemma pick_single (u : Slice J side t) (z : Stratum B A J side t H h) :
    pick u (Pi.single z (1 : K)) =
      if u = z.val.val.1 then unitVec K z.val.val.2 else 0 := by
  rw [pick,sum_eq_single_of_mem z (mem_univ _),Pi.single_eq_same,one_smul]
  exact fun a _ ha => by rw [Pi.single_eq_of_ne ha,zero_smul]

def decode (v : Layer B A J K side (bottom side+k) H h) : Chains B A J K side k :=
  fun j M => if hm : M.card = k then sign K side j M • pick (cell side j M hm) v else 0

lemma decode_cell (v : Layer B A J K side (bottom side+k) H h)
    (j : J) (M : Finset (Rest j)) (hm : M.card = k) :
    decode v j M = sign K side j M • pick (cell side j M hm) v := by
  rw [decode,dite_eq_left hm]

lemma decode_level (v : Layer B A J K side (bottom side+k) H h) (j : J) :
    Model.Level (Sigil.shelves B) (bottom side) h k (decode v j) := by
  constructor
  · exact fun M he => by rw [decode,dite_eq_right he]
  intro M x hx
  by_cases hm : M.card = k
  · rw [decode_cell v j M hm,Finsupp.smul_apply] at hx
    exact pick_pure _ v x (fun he => hx (by rw [he,smul_zero]))
  rw [decode,dite_eq_right hm,Finsupp.zero_apply] at hx
  exact (hx rfl).elim

def encode (y : Chains B A J K side k) (H h : ℕ) : Layer B A J K side (bottom side+k) H h :=
  fun a =>
    let u := a.val.val.1
    let M := trim u.val.1 u.val.2.val
    sign K side u.val.1 M * y u.val.1 M a.val.val.2

lemma encode_decode (v : Layer B A J K side (bottom side+k) H h) (hh : h ≤ H) :
    encode (decode v) H h = v := by
  funext a
  let u := a.val.val.1
  let M := trim u.val.1 u.val.2.val
  change sign K side u.val.1 M * decode v u.val.1 M a.val.val.2 = v a
  rw [decode_cell _ _ _ (trim_card side u),cell_trim,Finsupp.smul_apply,smul_eq_mul,
    ← mul_assoc,sign_square,one_mul,pick_apply _ _ _ (atom_height a) hh]
  rfl

lemma decode_encode (y : Chains B A J K side k) (hh : h ≤ H)
    (hy : ∀ j, Model.Level (Sigil.shelves B) (bottom side) h k (y j)) :
    decode (encode y H h) = y := by
  funext j M
  by_cases hm : M.card = k
  · ext x
    by_cases hx : measure B A (bottom side+k) x = h
    · rw [decode_cell _ _ _ hm,Finsupp.smul_apply,pick_apply _ _ x hx hh]
      change sign K side j M * (sign K side j (trim j (old side j M)) *
        y j (trim j (old side j M)) x) = _
      rw [trim_old,← mul_assoc,sign_square,one_mul]
    have h₁ := (decode_level (encode y H h) j).2 M x
    have h₂ := (hy j).2 M x
    exact (not_ne_iff.mp (mt h₁ hx)).trans (not_ne_iff.mp (mt h₂ hx)).symm
  rw [decode,dite_eq_right hm,(hy j).1 M hm]

lemma decode_inj (hh : h ≤ H) {u v : Layer B A J K side (bottom side+k) H h}
    (e : ∀ j, decode u j = decode v j) : u = v := by
  have he : decode u = decode v := funext e
  exact (encode_decode u hh).symm.trans
    ((congrArg (fun y => encode y H h) he).trans (encode_decode v hh))

lemma decode_zero (j : J) :
    decode (0 : Layer B A J K side (bottom side+k) H h) j = 0 := by
  funext M
  simp [decode,pick]

end GpFruit.Nuclear.Cube.Bridge
end
end

/- NuclearCubeBridgeMatrix -/
section
open GammaDwork Finset GpFruit.Rank.Tate GpFruit.Thin.Ordered GpFruit.Thin.Ordered.Slices
open GpFruit.Fiber.Koszul (parity)
open scoped Classical
noncomputable section
namespace GpFruit.Nuclear.Cube.Bridge

open Flat

variable {A B J K : Type} [Fintype A] [Fintype B] [Field K]
    {p : ℕ} [Fact p.Prime] {side : Bool} {t k H h : ℕ}
    [Fintype J] [LinearOrder J] {C : Data p J (Letters B A)}
    (A₀ : Integral C (heights B A)) (φ : padicValSubring p →+* K)
    (D : Model.Arrows (Sigil.shelves B) K J) (β : J → K)

def symbol (side : Bool) (t H h : ℕ) :
    Layer B A J K side (t+1) H h →ₗ[K] Layer B A J K side t H h :=
  let U := (heights B A).initial J side (t+1) H
  let V := (heights B A).initial J side t H
  (block U.weight V.weight ((U.matrix V (A₀.matrix side t)).map φ) h).mulVecLin

lemma symbol_single (z : Stratum B A J side (t+1) H h)
    (u : Stratum B A J side t H h) :
    symbol A₀ φ side t H h (Pi.single z 1) u =
      φ (A₀.matrix side t (unitVec (padicValSubring p) z.val.val) u.val.val) := by
  simp only [symbol,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
  rfl

section Rows

variable (side : Bool) (j : J) (M : Finset (Rest j)) (hm : M.card = k)
    (u : Slice J side (bottom side+k+1))

def hit (i : Rest j) := j = u.val.1 ∧ insert i.val (old side j M) = u.val.2.val

omit [Fintype J] in
lemma hit_iff (i : Rest j) (hi : i ∉ M) :
    cell side j (insert i M) (show (insert i M).card = k+1 by
      rw [card_insert_of_notMem hi,hm]) = u ↔ hit side j M u i := by
  simp only [hit,cell,Subtype.ext_iff,Prod.ext_iff,old_insert]

omit [Fintype J] in
lemma parity_map (φ : padicValSubring p →+* K) (l : J) (I : Finset J) :
    φ (parity (padicValSubring p) l I) = parity K l I := by
  rw [parity,parity,map_pow,map_neg,map_one]

omit [Fintype A] in
lemma unused (l : J) (hl : l ∉ (univ \ M).map (inclusion j))
    (x : Ball p (Marked J (Letters B A) side (bottom side+k+1))) :
    C.edge (cell side j M hm).val.2 l (spread side j x) = 0 := by
  let I := (cell side j M hm).val.2
  by_cases hi : l ∈ I.val
  · exact C.edge_in _ _ hi _
  have he : l = j := by
    by_contra hn
    let i : Rest j := ⟨l,hn⟩
    have hn' : i ∉ M := (mem_old side j M i).not.mp hi
    exact hl (mem_map.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,hn'⟩,rfl⟩)
  subst l
  have hoff : ¬ matchesSide side j (above I j hi) := by
    have hu : matchesSide side j I := (cell side j M hm).property
    unfold matchesSide at *
    split at hu
    · exact (hi hu).elim
    · rename_i h
      rw [ite_eq_right h]
      exact not_not.mpr (mem_insert_self _ _)
  rw [C.edge_out _ _ hi,spread_off hoff,map_zero,smul_zero]

lemma on_edge (i : Rest j) (hi : i ∉ M) (a : Letters B A (bottom side+k+1))
    (x : Letters B A (bottom side+k)) :
    C.edge (cell side j M hm).val.2 i.val (spread side j (basis p (u,a))) x =
      (padicValSubring p).subtype (parity (padicValSubring p) i.val (old side j M) *
        if hit side j M u i then arrow A₀ (bottom side+k) i.val (unitVec _ a) x else 0) := by
  have hi' : i.val ∉ (cell side j M hm).val.2.val := (mem_old side j M i).not.mpr hi
  rw [C.edge_out _ _ hi',face_point,WeightedC0.smul_apply]
  have he : (j = u.val.1 ∧ above (cell side j M hm).val.2 i.val hi' = u.val.2) ↔
      hit side j M u i := and_congr_right fun _ => Subtype.ext_iff
  rw [map_mul (padicValSubring p).subtype,parity_map]
  by_cases hit' : hit side j M u i
  · rw [ite_eq_left (he.mpr hit'),ite_eq_left hit']
    exact congrArg (parity ℂ_[p] i.val (old side j M) * ·)
      (Bounded.entry ((heights B A).finite _) (A₀.edge _ i.val) a x).symm
  rw [ite_eq_right (he.not.mpr hit'),ite_eq_right hit',map_zero,WeightedC0.zero_apply,map_zero]
  rfl

lemma val_sum {I : Type} (s : Finset I) (f : I → padicValSubring p) :
    ((∑ i ∈ s, f i : padicValSubring p) : ℂ_[p]) = ∑ i ∈ s, (f i : ℂ_[p]) :=
  map_sum (padicValSubring p).subtype _ _

set_option maxHeartbeats 800000 in
lemma matrix_cell (a : Letters B A (bottom side+k+1))
    (x : Letters B A (bottom side+k)) :
    A₀.matrix side (bottom side+k) (unitVec _ (u,a)) (cell side j M hm,x) =
      ∑ i ∈ univ \ M, parity (padicValSubring p) i.val (old side j M) *
        if hit side j M u i then arrow A₀ (bottom side+k) i.val (unitVec _ a) x else 0 := by
  apply Subtype.ext
  rw [unitVec,A₀.entry,← get_apply,C.cutLower_apply,C.lower_apply,WeightedC0.sum_apply]
  rw [← sum_subset (subset_univ ((univ \ M).map (inclusion j))) (by
    intro l _ hl
    change C.edge (cell side j M hm).val.2 l (spread side j (basis p (u,a))) x = 0
    rw [unused side j M hm l hl,WeightedC0.zero_apply])]
  rw [sum_map,val_sum]
  apply sum_congr rfl
  exact fun i hi => on_edge A₀ side j M hm u i (mem_sdiff.mp hi).2 a x

set_option maxHeartbeats 800000 in
lemma pick_symbol (z : Stratum B A J side (bottom side+k+1) H h) (hh : h ≤ H) :
    pick (cell side j M hm) (symbol A₀ φ side (bottom side+k) H h (Pi.single z 1)) =
      ∑ i ∈ univ \ M, parity K i.val (old side j M) •
        if hit side j M z.val.val.1 i then
          Sigil.portion φ (measure B A (bottom side+k)) h
            (arrow A₀ (bottom side+k) i.val (unitVec _ z.val.val.2))
        else 0 := by
  ext x
  rw [Finsupp.finsetSum_apply]
  by_cases hx : measure B A (bottom side+k) x = h
  · rw [pick_apply _ _ _ hx hh,symbol_single]
    change φ (A₀.matrix side (bottom side+k) (unitVec _ (z.val.val.1,z.val.val.2))
      (cell side j M hm,x)) = _
    rw [matrix_cell,map_sum]
    apply sum_congr rfl
    intro i _
    rw [map_mul,parity_map,Finsupp.smul_apply,smul_eq_mul]
    split
    · rw [Sigil.portion_apply,ite_eq_left hx]
    · rw [map_zero,Finsupp.zero_apply]
  have hz := pick_pure (cell side j M hm) (symbol A₀ φ side (bottom side+k) H h
    (Pi.single z 1)) x
  rw [not_ne_iff.mp (mt hz hx)]
  symm
  apply sum_eq_zero
  intro i _
  rw [Finsupp.smul_apply]
  split
  · rw [Sigil.portion_apply,ite_eq_right hx,smul_zero]
  · rw [Finsupp.zero_apply,smul_zero]

end Rows
end GpFruit.Nuclear.Cube.Bridge
end
end
