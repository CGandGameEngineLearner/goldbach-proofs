import Conjectures.TriangleLogSaving.Pa03.Merge

namespace PA3
open Finset
variable {j e i : ℕ} {w x y u v p q : Signal}

theorem frozen (r : Realized 181 e w x y leftN) (s : Realized 182 e w u v rightN)
    (hp : Fiber e w p) (hq : Fiber e w q) (hi : i < 181) (ne : i ≠ e)
    (h₁ : i ≠ 128) (h₂ : i ≠ 135) (h₃ : i ≠ 160) : readAt p i = readAt q i := by
  by_contra hn
  have mv : moves e w i := ⟨hi,ne,p,q,hp,hq,hn⟩
  have h := List.all_eq_true.mp only i (List.mem_range.mpr hi)
  have a := linked_of_move mv (r.mv (show 128 ∈ leftN.2 by decide))
  have b := linked_of_move mv (r.mv (show 135 ∈ leftN.2 by decide))
  have c := linked_of_move mv (s.mv (show 160 ∈ rightN.2 by decide))
  simp [onlyThree,a,b,c,h₁,h₂,h₃] at h

theorem Miss.nzErased (m : Miss j e w x y) : delta x y e ≠ 0 := by
  intro hz
  obtain ⟨a,b,c,hab,hbc,hc,ht,hcov⟩ := ouCover ouFF ouFF_checked (fun i => x i + y i)
    (fun i hi => add_pos (m.fx.1 i hi) (m.fy.1 i hi))
  let d := fun i => x i - y i
  have hs (i : ℕ) (hi : i < 184) (ha : i ≠ a) (hb : i ≠ b) (hc' : i ≠ c)
      (hj : i ≠ j) : ouLin (ouRow i) d = 0 := by
    by_cases h : i = e
    · subst i
      rw [show d = (fun k => x k - y k) from rfl, ouLin_sub]
      exact hz
    refine ouDiff _ _ _ (m.sq hi h hj) ?_
    intro hu
    exact (hcov i hi hu).elim ha (fun z => z.elim hb hc')
  have hzero := ouK_sound a b c hab hbc hc ht j (fun i => ouLin (ouRow i) d) hs
    (ouK_real (fun _ h => standard h) d)
  apply m.diff
  intro a ha
  exact sub_eq_zero.mp (ouDot_full span d (fun i hi => hzero i (by omega)) a ha)

theorem unshared {i k : ℕ} (px : Pos x) (py : Pos y)
    (hi : i < 184) (hk : k < 184) (hn : adj i k = false)
    (a : readAt x i ^ 2 = readAt y i ^ 2)
    (b : readAt x k ^ 2 = readAt y k ^ 2)
    (h : readAt x k ≠ readAt y k) : readAt x i = readAt y i := by
  by_contra hx
  obtain ⟨l,m,n,_,_,_,hg,hc⟩ := ouCover graph linked (fun s => x s + y s)
    (fun s hs => add_pos (px s hs) (py s hs))
  have f := hc i hi (by rw [ouLin_add]; exact sum_zero a hx)
  have g := hc k hk (by rw [ouLin_add]; exact sum_zero b h)
  simp only [graph,Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨⟨lm,ln⟩,mn⟩,ml⟩,nl⟩,nm⟩ := hg
  have aa : adj i k = true := by
    have refl (v : ℕ) : adj v v = true := by simp [adj]
    rcases f with rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl
    · exact refl _
    · exact lm
    · exact ln
    · exact ml
    · exact refl _
    · exact mn
    · exact nl
    · exact nm
    · exact refl _
  rw [aa] at hn
  contradiction

set_option maxHeartbeats 3000000 in
theorem last_realized (r : Realized 181 e w x y leftN) (s : Realized 182 e w u v rightN)
    (m : Miss 183 e w p q) : Realized 183 e w p q lastN := by
  have he := r.s.er
  have h1 : e ≠ 128 := r.s.other.1
  have h2 : e ≠ 135 := r.s.other.2.1
  have h3 : e ≠ 160 := s.s.other.2.1
  have ha : readAt p 128 = readAt q 128 ∨ readAt p 181 = readAt q 181 := by
    by_cases h : readAt p 181 = readAt q 181
    · exact Or.inr h
    exact Or.inl (unshared m.fx.1 m.fy.1 (by decide) (by decide) (by decide +kernel)
      (m.sq (by decide) (Ne.symm h1) (by decide)) (m.matchSq 181 le_rfl (by decide) (by decide)) h)
  have hb : readAt p 160 = readAt q 160 ∨ readAt p 182 = readAt q 182 := by
    by_cases h : readAt p 182 = readAt q 182
    · exact Or.inr h
    exact Or.inl (unshared m.fx.1 m.fy.1 (by decide) (by decide) (by decide +kernel)
      (m.sq (by decide) (Ne.symm h3) (by decide)) (m.matchSq 182 (by decide) (by decide) (by decide)) h)
  have out (i : ℕ) (hi : i < 184) (ne : i ≠ e) (nj : i ≠ 183) (n₁ : i ≠ 135)
      (pa : i ≠ 128 ∨ readAt p 128 = readAt q 128) (pb : i ≠ 160 ∨ readAt p 160 = readAt q 160)
      (pc : i ≠ 181 ∨ readAt p 181 = readAt q 181) (pd : i ≠ 182 ∨ readAt p 182 = readAt q 182) :
      delta p q i = 0 := by
    apply sub_eq_zero.mpr
    by_cases a : i = 128
    · subst i; exact pa.resolve_left (not_not.mpr rfl)
    by_cases b : i = 160
    · subst i; exact pb.resolve_left (not_not.mpr rfl)
    by_cases c : i = 181
    · subst i; exact pc.resolve_left (not_not.mpr rfl)
    by_cases d : i = 182
    · subst i; exact pd.resolve_left (not_not.mpr rfl)
    exact frozen r s m.fx m.fy (by omega) ne a n₁ b
  have vv : valid 183 := Or.inr (Or.inr rfl)
  have finish (n : Node) (hn : n ∈ triples 183) (hs : Support 183 e (delta p q) n.1) :
      Realized 183 e w p q lastN := by
    have hh : Realized 183 e w p q n := ⟨m,hn,hs⟩
    exact last_case r s hh ▸ hh
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · apply finish lastN (by decide)
    refine ⟨by decide,by decide,by decide,he,vv,⟨h2,by change e ≠ 181; omega,by change e ≠ 182; omega⟩,
      by decide,m.nzErased,?_,orth vv p q⟩
    exact fun i hi a b c ne nj => out i hi ne nj a (.inr ha) (.inr hb) (.inl b) (.inl c)
  · apply finish rightN (by decide)
    refine ⟨by decide,by decide,by decide,he,vv,⟨h2,h3,by change e ≠ 181; omega⟩,
      by decide,m.nzErased,?_,orth vv p q⟩
    exact fun i hi a b c ne nj => out i hi ne nj a (.inr ha) (.inl b) (.inl c) (.inr hb)
  · apply finish leftN (by decide)
    refine ⟨by decide,by decide,by decide,he,vv,⟨h1,h2,by change e ≠ 182; omega⟩,
      by decide,m.nzErased,?_,orth vv p q⟩
    exact fun i hi a b c ne nj => out i hi ne nj b (.inl a) (.inr hb) (.inr ha) (.inl c)
  · apply finish ((128,135,160),[128,135,160]) (by decide)
    refine ⟨by decide,by decide,by decide,he,vv,⟨h1,h2,h3⟩,
      by decide,m.nzErased,?_,orth vv p q⟩
    exact fun i hi a b c ne nj => out i hi ne nj b (.inl a) (.inl c) (.inr ha) (.inr hb)
end PA3
