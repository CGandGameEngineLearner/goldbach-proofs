import Conjectures.EdgePublic.FerroCycleDensityMagnetization.Base

noncomputable section
namespace FTOD.CD
open Filter Finset Equiv Clock
open scoped Classical

abbrev Link := Z × Fin 3

def track (l : ℕ) (e : Link) : Edge l := (md l e.1,e.2)
def nextZ (e : Link) : Z := fun i => e.1 i + if i=e.2 then 1 else 0
def stepPair (e : Link) := (e.1,nextZ e)
def beforeZ (e : Link) : Link :=
  (fun i => e.1 i - if i=e.2 then 1 else 0, e.2)
def cloud (S : Finset Z) :=
  let A := S ×ˢ (univ : Finset (Fin 3))
  A ∪ A.image beforeZ

lemma nextZ_md (l : ℕ) (e : Link) :
    FSM.tip (track l e) = md l (nextZ e) := by
  funext i
  simp only [nextZ,track,FSM.tip,md,FSM.md,Int.cast_add]
  by_cases hi : i = e.2 <;> simp [hi]

lemma tau_track (l : ℕ) (e : Link) :
    tau l (track l e) = swap (md l e.1) (md l (nextZ e)) := by
  rw [tau,FSM.tau,nextZ_md]
  rfl

lemma cloud_card (S : Finset Z) : (cloud S).card ≤ 6 * S.card := by
  have hh : (S ×ˢ (univ : Finset (Fin 3))).card = S.card * 3 := by simp
  unfold cloud
  dsimp only
  refine (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans ?_)
  rw [hh]
  omega

lemma cloud_inj (S : Finset Z) :
    ∀ᶠ l in atTop, Set.InjOn (track l) (cloud S) := by
  filter_upwards [Two.md_distinct ((cloud S).image Prod.fst)] with l hl
  intro e he f hf hef
  exact Prod.ext (hl (mem_image_of_mem _ he) (mem_image_of_mem _ hf) (congrArg Prod.fst hef))
    (show (track l e).2 = (track l f).2 from congrArg Prod.snd hef)

lemma missed {S : Finset Z} {l : ℕ} {e : Edge l} (h : e ∉ (cloud S).image (track l))
    {z : Z} (hz : z ∈ S) : tau l e (md l z) = md l z := by
  apply swap_apply_of_ne_of_ne
  · intro he
    exact h (mem_image.mpr ⟨(z,e.2),mem_union_left _ (mk_mem_product hz (mem_univ _)),
      Prod.ext he rfl⟩)
  · intro he
    apply h
    refine mem_image.mpr ⟨beforeZ (z,e.2),mem_union_right _ (mem_image_of_mem beforeZ
      (mk_mem_product hz (mem_univ _))),Prod.ext ?_ rfl⟩
    funext i
    have hi := congrFun he i
    change _ = e.1 i
    simp only [track,beforeZ,md,FSM.md,Int.cast_sub] at *
    simp only [FSM.tip] at hi
    rw [hi]
    split <;> simp

variable {ι : Type} [Fintype ι]

def sites (y : ι → Z) (p : List (Z × Z)) :=
  univ.image y ∪ (p.toFinset.image Prod.fst ∪ p.toFinset.image Prod.snd)

def links (y : ι → Z) (p : List (Z × Z)) := cloud (sites y p)

lemma links_card (y : ι → Z) (p : List (Z × Z)) :
    (links y p).card ≤ 12 * (Fintype.card ι + p.length + 1) := by
  refine (cloud_card _).trans ?_
  have h : (sites y p).card ≤ Fintype.card ι + (p.length + p.length) := by
    apply (card_union_le _ _).trans
    refine Nat.add_le_add (card_image_le.trans (card_univ.le)) ?_
    exact (card_union_le _ _).trans (Nat.add_le_add
      (card_image_le.trans (List.toFinset_card_le p)) (card_image_le.trans (List.toFinset_card_le p)))
  omega

lemma perm_comm {l : ℕ} (u : G l) (p : List (Z × Z))
    (h : ∀ z ∈ p, u (md l z.1) = md l z.1 ∧ u (md l z.2) = md l z.2) :
    u * perm l p = perm l p * u := by
  induction p with
  | nil => simp [perm]
  | cons z p ih =>
    obtain ⟨h1,h2⟩ := h z (List.mem_cons_self)
    have hi := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have hs : u * swap (md l z.1) (md l z.2) = swap (md l z.1) (md l z.2) * u := by
      have hsw := swap_apply_apply u (md l z.1) (md l z.2)
      rw [h1,h2] at hsw
      exact mul_inv_eq_iff_eq_mul.mp hsw.symm
    rw [show perm l (z::p) = swap (md l z.1) (md l z.2) * perm l p by simp [perm],
      ← mul_assoc,hs,mul_assoc,hi,mul_assoc]

lemma miss_both {l : ℕ} {e : Edge l} (y : ι → Z) (p : List (Z × Z))
    (h : e ∉ (links y p).image (track l)) :
    (tau l e) ∘ md l ∘ y = md l ∘ y ∧
      tau l e * perm l p = perm l p * tau l e := by
  refine ⟨funext fun i => missed h (mem_union_left _ (mem_image_of_mem y (mem_univ i))),
    perm_comm _ _ fun z hz => ⟨?_,?_⟩⟩
  · exact missed h (mem_union_right _ (mem_union_left _
      (mem_image_of_mem Prod.fst (List.mem_toFinset.mpr hz))))
  · exact missed h (mem_union_right _ (mem_union_right _
      (mem_image_of_mem Prod.snd (List.mem_toFinset.mpr hz))))

lemma swap_md (a b z : Z) :
    ∀ᶠ l in atTop, swap (md l a) (md l b) (md l z) = md l (swap a b z) := by
  by_cases ha : z = a
  · subst z
    simp
  by_cases hb : z = b
  · subst z
    simp
  filter_upwards [md_ne_eventually ha,md_ne_eventually hb] with l h1 h2
  rw [swap_apply_of_ne_of_ne h1 h2,swap_apply_of_ne_of_ne ha hb]

lemma act_md (e : Link) (y : ι → Z) :
    ∀ᶠ l in atTop, (tau l (track l e)) ∘ md l ∘ y =
      md l ∘ (swap e.1 (nextZ e) ∘ y) := by
  filter_upwards [eventually_all.mpr (fun i => swap_md e.1 (nextZ e) (y i))] with l hl
  rw [tau_track]
  exact funext hl

end FTOD.CD
