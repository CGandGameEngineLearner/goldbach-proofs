import Mathlib
import Conjectures.CenterManuscripts.SurfaceUniformNegativeCount.Limit
import Conjectures.CenterManuscripts.SurfaceUniformNegativeCount.Tags
namespace Twig
noncomputable section

open SurfaceCore SurfaceGrowthGap SGrid

def code : Word → ℤ
  | [] => 0
  | i::w => step i (code w)

def start (i : Fin 3) : State := ⟨i, i+1, i+2, step i 0⟩
lemma start_ok (i : Fin 3) : Ok (start i) := by unfold Ok; fin_cases i <;> decide

def spell (s : State) (w : Word) : Path → Word
  | [] => w
  | t::p => spell (go s t) ((go s t).i :: w) p
termination_by p => p.length

def ht (w : Word) (i : Fin 3) : ℝ := (expVec w i : ℝ)+1

lemma sum_oth {s : State} (hs : Ok s) (w : Word) :
    ht (s.i::w) s.i = ht w s.j + ht w s.k := by
  have he : othSum (expVec w) s.i = expVec w s.j + expVec w s.k := by
    obtain ⟨i,j,k,z⟩ := s
    simp only [Ok] at hs
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [othSum] at hs ⊢ <;>
      first | rfl | exact add_comm _ _
  simp only [ht, expVec_cons_self, he]
  push_cast
  ring

def Via (w : Word) (s : State) (i : Fin 3) (p : Path) :=
  Ok s ∧ s.z = code w ∧ ht w s.i = ht w s.j + ht w s.k ∧ p.length+1=w.length ∧
    ∀ u, spell (start i) [i] (p++u) = spell s w u ∧ val (start i) (p++u) = val s u ∧
      cost 1 1 (p++u) = cost (ht w s.j) (ht w s.k) u

lemma extend {w : Word} {s : State} {i : Fin 3} {p : Path} (h : Via w s i p) (a : Bool) :
    Via ((go s a).i::w) (go s a) i (p++[a]) := by
  obtain ⟨hs,hc,hh,hl,hp⟩ := h
  have ho : Ok (go s a) := by cases a; exact hs.goF; exact hs.goT
  have he (k : Fin 3) (hk : (go s a).i ≠ k) : ht ((go s a).i::w) k = ht w k := by
    rw [ht,expVec_cons_ne _ _ hk.symm]; rfl
  refine ⟨ho,?_,?_,by simp [hl],?_⟩
  · cases a <;> simp [code,go,hc]
  · rw [sum_oth ho, he _ ho.1, he _ ho.2.1]
  intro u
  rw [List.append_assoc, List.singleton_append, he _ ho.1, he _ ho.2.1]
  obtain ⟨e1,e2,e3⟩ := hp (a::u)
  rw [e1,e2,e3,spell,val]
  cases a <;> simp [cost,go,hh]

lemma route (i : Fin 3) (w : Word) (h : Reduced (i::w)) :
    ∃ (s : State) (j : Fin 3) (p : Path), s.i = i ∧ Via (i::w) s j p := by
  induction w generalizing i with
  | nil =>
    refine ⟨start i,i,[],rfl,start_ok i,rfl,?_,rfl,?_⟩
    · have ho := start_ok i
      change ht ((start i).i::[]) (start i).i = _
      rw [sum_oth ho]
      simp only [ht, expVec_cons_ne _ _ (show (start i).j ≠ i from ho.1.symm),
        expVec_cons_ne _ _ (show (start i).k ≠ i from ho.2.1.symm)]
    · have ho := start_ok i
      intro u
      rw [List.nil_append]
      refine ⟨rfl,rfl,?_⟩
      simp only [ht,expVec_cons_ne _ _ (show (start i).j ≠ i from ho.1.symm),
        expVec_cons_ne _ _ (show (start i).k ≠ i from ho.2.1.symm)]
      simp [expVec]
  | cons l w ih =>
    obtain ⟨s,j,p,hl,hp⟩ := ih l (SurfaceCore.reduced_tail h)
    have hn : i ≠ l := by simpa using h 0 (by simp)
    have ho := hp.1
    have hi : i = s.j ∨ i = s.k := by unfold Ok at ho; omega
    rcases hi with rfl|rfl
    · exact ⟨_,j,_,rfl,extend hp true⟩
    · exact ⟨_,j,_,rfl,extend hp false⟩

def ws (P : ℤ → Prop) (L : ℝ) (R : ℕ) :=
  {w : Word | Reduced w ∧ need R < w.length ∧ P (code w) ∧ ∀ i, ht w i ≤ L}

def group (P : ℤ → Prop) (L : ℝ) (R : ℕ) (j : Fin 3) :=
  spell (start j) [j] '' hits P L (need R) (start j) 1 1

lemma ws_count {P : ℤ → Prop} {R : ℕ} (hR : 1 ≤ R) (hP : Sep R P) (L : ℝ) :
    (ws P L R).Finite ∧ ((ws P L R).ncard:ℝ) ≤ 60/R * L^2 := by
  let G := group P L R
  have hs : ws P L R ⊆ G 0 ∪ G 1 ∪ G 2 := by
    rintro (_|⟨i,w⟩) ⟨hr,hn,hv,hl⟩
    · simp at hn
    obtain ⟨s,j,p,hi,_,he,hh,hp,h⟩ := route i w hr
    have hg : i::w ∈ G j := by
      obtain ⟨h1,h2,h3⟩ := h []
      simp only [List.append_nil,spell,val,cost,he,← hh,hi] at h1 h2 h3
      exact ⟨p,⟨h3.le.trans (hl i), by omega, h2.symm ▸ hv⟩,h1⟩
    fin_cases j
    · exact Or.inl (Or.inl hg)
    · exact Or.inl (Or.inr hg)
    · exact Or.inr hg
  have hfin (j : Fin 3) := hits_fin P L (need R) (start j) (le_refl 1) (le_refl 1)
  have hf (j : Fin 3) : (G j).Finite := (hfin j).image _
  have hb (j : Fin 3) : ((G j).ncard:ℝ) ≤ 20/R * L^2 := by
    apply le_trans (Nat.cast_le.mpr (Set.ncard_image_le (hfin j)))
    simpa [cnt,mass] using thin L hR hP _ 1 1 _ (start_ok j) le_rfl le_rfl (by norm_num) le_rfl
  have hu := ((hf 0).union (hf 1)).union (hf 2)
  refine ⟨hu.subset hs, ?_⟩
  have hn := (Set.ncard_le_ncard hs hu).trans ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add (Set.ncard_union_le _ _) le_rfl))
  have hh := (Nat.cast_le (α := ℝ)).mpr hn
  push_cast at hh
  have he : (60:ℝ)/R * L^2 = 3*(20/R * L^2) := by ring
  rw [he]
  linarith [hb 0,hb 1,hb 2]

end
end Twig
