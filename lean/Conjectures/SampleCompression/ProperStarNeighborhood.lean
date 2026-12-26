import Mathlib

/-!
Exact fractional sample compression by random priorities

A proper decoder chooses a row minimizing its last exposed token in a
random order. A successful row with few tokens beats all competitors
meeting a disjoint set of blockers whenever its tokens precede them.
The fixed-size score and law are in the conventions of the sample
compression tasks FixedLengthWitness and FiniteCoverMenu.
The proof uses the elementary random-order count underlying
the Bollobás two-families inequality. All counting is finite.
The star certificate follows the teaching-dimension argument of
Hanneke and Yang, Minimax Analysis of Active Learning (2015),
Theorem 13 and Section 7.3.1. SC06 Power Rate, Section 2,
supplies the finite labeled sample model. The mixed proper bound here
is an original derivation. The proof uses only Mathlib.
-/

noncomputable section
open scoped Classical
open Finset

namespace StarPerturbation

section Orders

variable {Y : Type} [Fintype Y]

abbrev OrderOn (Y : Type) [Fintype Y] := Y ≃ Fin (Fintype.card Y)

def early (A B : Finset Y) (w : OrderOn Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, w x < w y

private lemma move {A B C D : Finset Y}
    (h : Disjoint A B) (h' : Disjoint C D) (e : A ∪ B = C ∪ D)
    (ca : A.card = C.card) (cb : B.card = D.card) :
    ∃ p : Equiv.Perm Y, (∀ x ∈ A, p x ∈ C) ∧ (∀ x ∈ B, p x ∈ D) := by
  let f := Finset.equivOfCardEq ca
  let g := Finset.equivOfCardEq cb
  let p (x : Y) : Y :=
    if ha : x ∈ A then f ⟨x,ha⟩ else if hb : x ∈ B then g ⟨x,hb⟩ else x
  have pa (x) (hx : x ∈ A) : p x = f ⟨x,hx⟩ := by simp [p,hx]
  have pb (x) (hx : x ∈ B) : p x = g ⟨x,hx⟩ := by
    simp [p,hx,disjoint_right.mp h hx]
  have pc (x) (hx : x ∈ A) : p x ∈ C := (pa x hx).symm ▸ (f ⟨x,hx⟩).property
  have pd (x) (hx : x ∈ B) : p x ∈ D := (pb x hx).symm ▸ (g ⟨x,hx⟩).property
  have po (x) (ha : x ∉ A) (hb : x ∉ B) : p x ∉ C ∪ D := by
    rw [← e]
    simp [p,ha,hb]
  have inj : Function.Injective p := by
    intro x y eq
    by_cases xa : x ∈ A
    · by_cases ya : y ∈ A
      · rw [pa _ xa,pa _ ya] at eq
        exact congrArg Subtype.val (f.injective (Subtype.ext eq))
      by_cases yb : y ∈ B
      · exact (disjoint_left.mp h' (pc _ xa) (eq ▸ pd _ yb)).elim
      exact (po y ya yb (mem_union_left _ (eq ▸ pc _ xa))).elim
    by_cases xb : x ∈ B
    · by_cases ya : y ∈ A
      · exact (disjoint_left.mp h' (pc _ ya) (eq ▸ pd _ xb)).elim
      by_cases yb : y ∈ B
      · rw [pb _ xb,pb _ yb] at eq
        exact congrArg Subtype.val (g.injective (Subtype.ext eq))
      exact (po y ya yb (mem_union_right _ (eq ▸ pd _ xb))).elim
    by_cases ya : y ∈ A
    · exact (po x xa xb (mem_union_left _ (eq ▸ pc _ ya))).elim
    by_cases yb : y ∈ B
    · exact (po x xa xb (mem_union_right _ (eq ▸ pd _ yb))).elim
    simpa [p,xa,xb,ya,yb] using eq
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj),pc,pd⟩

private lemma first (w : OrderOn Y) (U : Finset Y) (a : ℕ) (ha : a ≤ U.card) :
    ∃ C ∈ U.powersetCard a, early C (U \ C) w := by
  let r (x : Y) := (w x).val
  obtain ⟨C,hC,small⟩ := exists_min_image (U.powersetCard a)
    (fun C => ∑ x ∈ C, r x) (powersetCard_nonempty.mpr ha)
  refine ⟨C,hC,?_⟩
  intro x hx y hy
  obtain ⟨yu,yn⟩ := mem_sdiff.mp hy
  obtain ⟨cs,cc⟩ := mem_powersetCard.mp hC
  have nye : y ∉ C.erase x := fun h => yn (mem_of_mem_erase h)
  have hD : insert y (C.erase x) ∈ U.powersetCard a := by
    refine mem_powersetCard.mpr ⟨insert_subset yu ((erase_subset _ _).trans cs),?_⟩
    rw [card_insert_of_notMem nye,card_erase_add_one hx,cc]
  have hle := small _ hD
  rw [sum_insert nye,← C.add_sum_erase r hx] at hle
  exact lt_of_le_of_ne (Nat.le_of_add_le_add_right hle)
    (fun e => yn (w.injective e ▸ hx))

/-- The fraction of orders putting all of A before B is at least the
reciprocal of the indicated binomial coefficient. -/
lemma order_count (A B : Finset Y) (h : Disjoint A B) :
    Fintype.card (OrderOn Y) ≤ (A.card+B.card).choose A.card *
      (univ.filter (early A B)).card := by
  let U := A ∪ B
  have cu : U.card = A.card + B.card := card_union_of_disjoint h
  have each (C : Finset Y) (hc : C ∈ U.powersetCard A.card) :
      (univ.filter (early C (U \ C))).card ≤ (univ.filter (early A B)).card := by
    obtain ⟨cs,cc⟩ := mem_powersetCard.mp hc
    have cb : B.card = (U \ C).card := by rw [card_sdiff_of_subset cs,cu,cc]; omega
    obtain ⟨p,pa,pb⟩ := move h disjoint_sdiff (show A ∪ B = C ∪ (U \ C) from
      (union_sdiff_of_subset cs).symm) cc.symm cb
    apply card_le_card_of_injOn (fun w : OrderOn Y => p.trans w)
    · intro w hw
      refine mem_filter.mpr ⟨mem_univ _,fun x hx y hy => ?_⟩
      exact (mem_filter.mp hw).2 _ (pa x hx) _ (pb y hy)
    intro w _ v _ eq
    apply Equiv.ext
    intro x
    simpa using congrArg (fun e : OrderOn Y => e (p.symm x)) eq
  calc
    _ = (univ : Finset (OrderOn Y)).card := card_univ.symm
    _ ≤ ((U.powersetCard A.card).biUnion fun C => univ.filter (early C (U \ C))).card := by
      apply card_le_card
      intro w _
      obtain ⟨C,hc,he⟩ := first w U A.card (by rw [cu]; omega)
      exact mem_biUnion.mpr ⟨C,hc,mem_filter.mpr ⟨mem_univ _,he⟩⟩
    _ ≤ ∑ C ∈ U.powersetCard A.card, (univ.filter (early C (U \ C))).card :=
      card_biUnion_le
    _ ≤ ∑ _C ∈ U.powersetCard A.card, (univ.filter (early A B)).card :=
      sum_le_sum each
    _ = _ := by rw [sum_const,smul_eq_mul,card_powersetCard,cu]

end Orders

abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Kernel (X : Type) := Sample X → (X → Bool) → ℝ

variable {X Y : Type} [Fintype X] [Fintype Y]

def fits (h : X → Bool) (S : Sample X) : Prop :=
  ∀ x b, (x,b) ∈ S → h x = b

def real (H : Set (X → Bool)) (S : Sample X) : Prop :=
  ∃ h ∈ H, fits h S

def proper (H : Set (X → Bool)) (q : Kernel X) : Prop :=
  (∀ K h, 0 ≤ q K h) ∧ (∀ K, (∑ h, q K h) = 1) ∧
  ∀ K h, 0 < q K h → h ∈ H ∧ (real H K → fits h K)

def hit (q : Kernel X) (K S : Sample X) : ℝ :=
  ∑ h : X → Bool, if fits h S then q K h else 0

variable {H : Set (X → Bool)}

omit [Fintype X] in
private lemma restrict {h : X → Bool} {K S : Sample X} (hs : fits h S) (hk : K ⊆ S) :
    fits h K := fun x b hb => hs x b (hk hb)

private def finish (w : OrderOn Y) (c : Finset Y) : ℕ :=
  c.sup fun y => (w y).val + 1

/-- One law serves every pair of a short certificate and a blocker set.
An output whose tokens avoid the blockers must fit the full sample. -/
theorem priority (hH : H.Nonempty) (c : Sample X → (X → Bool) → Finset Y) :
    ∃ q : Kernel X, proper H q ∧
      ∀ (K S : Sample X), K ⊆ S → ∀ h ∈ H, fits h S → ∀ B : Finset Y,
        Disjoint (c K h) B →
        (∀ g ∈ H, fits g K → Disjoint (c K g) B → fits g S) →
        1 ≤ (↑(((c K h).card + B.card).choose (c K h).card) : ℝ) * hit q K S := by
  let I := OrderOn Y
  let L (K : Sample X) := univ.filter fun g => g ∈ H ∧ (real H K → fits g K)
  have ne (K : Sample X) : (L K).Nonempty := by
    by_cases hr : real H K
    · obtain ⟨h,hm,hf⟩ := hr
      exact ⟨h,mem_filter.mpr ⟨mem_univ _,hm,fun _ => hf⟩⟩
    exact ⟨hH.choose,mem_filter.mpr ⟨mem_univ _,hH.choose_spec,fun h => (hr h).elim⟩⟩
  choose f hf best using
    fun (K : Sample X) (w : I) => exists_min_image (L K) (fun g => finish w (c K g)) (ne K)
  have ok (K) (w) := (mem_filter.mp (hf K w)).2
  have : Nonempty I := ⟨Fintype.equivFin Y⟩
  let N : ℝ := Fintype.card I
  have np : 0 < N := by unfold N; exact_mod_cast (Fintype.card_pos (α := I))
  let q (K : Sample X) (g : X → Bool) := ∑ w : I, if f K w = g then N⁻¹ else 0
  refine ⟨q,⟨?_,?_,?_⟩,?_⟩
  · intro K g
    exact sum_nonneg fun _ _ => by split <;> positivity
  · intro K
    unfold q
    rw [sum_comm]
    simp [N]
  · intro K g hg
    by_contra no
    have h0 (w) : f K w ≠ g := fun eq => no (eq ▸ ok K w)
    simp [q,h0] at hg
  intro K S ks h hm hs B db wins
  have lk : h ∈ L K := mem_filter.mpr ⟨mem_univ _,hm,fun _ => restrict hs ks⟩
  have success (w : I) (hw : early (c K h) B w) : fits (f K w) S := by
    apply wins _ (ok K w).1 ((ok K w).2 ⟨h,hm,restrict hs ks⟩)
    refine disjoint_left.mpr fun y hy hb => ?_
    have low : (w y).val + 1 ≤ finish w (c K h) :=
      (le_sup (f := fun z => (w z).val + 1) hy).trans (best K w h lk)
    have hi : finish w (c K h) < (w y).val + 1 := by
      unfold finish
      refine (Finset.sup_lt_iff (by exact Nat.succ_pos _)).mpr fun x hx => ?_
      exact Nat.succ_lt_succ (hw x hx y hb)
    exact hi.not_ge low
  let W := (univ : Finset I).filter (early (c K h) B)
  have lower : (W.card : ℝ) * N⁻¹ ≤ hit q K S := by
    unfold hit q
    simp_rw [ite_sum_zero]
    rw [sum_comm]
    calc
      _ = ∑ _w ∈ W, N⁻¹ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ w ∈ W, ∑ g : X → Bool, if fits g S then
            (if f K w = g then N⁻¹ else 0) else 0 := by
        apply sum_le_sum
        intro w hw
        have fw := success w (mem_filter.mp hw).2
        exact le_trans (by simp [fw])
          (single_le_sum (f := fun g => if fits g S then (if f K w = g then N⁻¹ else 0) else 0)
            (fun _ _ => by split_ifs <;> positivity) (mem_univ (f K w)))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ W)
        (fun w _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity)
  have cnt : N ≤ (↑(((c K h).card + B.card).choose (c K h).card) : ℝ) * W.card := by
    unfold N W
    exact_mod_cast order_count (c K h) B db
  calc
    1 = N * N⁻¹ := (mul_inv_cancel₀ np.ne').symm
    _ ≤ _ := (mul_le_mul_of_nonneg_right cnt (inv_nonneg.mpr np.le)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left lower (by positivity))


private lemma hit_nonneg {q : Kernel X} (hp : proper H q) (K S : Sample X) :
    0 ≤ hit q K S := sum_nonneg fun g _ => by split; exact hp.1 _ _; exact le_rfl

private lemma add_choose {a b u v : ℕ} (h : a ≤ u) (g : b ≤ v) :
    (a+b).choose a ≤ (u+v).choose u := by
  have e : (a+b).choose a ≤ (a+v).choose a := Nat.choose_le_choose _ (by omega)
  apply e.trans
  rw [Nat.choose_symm_add, Nat.choose_symm_add (a := u)]
  exact Nat.choose_le_choose _ (by omega)

def diff (f g : X → Bool) := (univ : Finset X).filter fun x => g x ≠ f x
end StarPerturbation

/-!
A class may be an arbitrary subclass of a sparse corruption of a class
of bounded star number. Neither the class nor its dictionary has to
have a bounded Hamming radius. Neither the clean labels nor the
correction positions are provided to the decoder.
-/

namespace StarPerturbation

variable {X : Type} [Fintype X] {H C : Set (X → Bool)} {a r : ℕ}

/-- A star uses a central trace and, for each coordinate, one trace
obtained by changing just that coordinate on the displayed set. -/
def starBound (C : Set (X → Bool)) (a : ℕ) : Prop :=
  ∀ f ∈ C, ∀ U : Finset X, (∀ x ∈ U, ∃ g ∈ C, g x ≠ f x ∧
    ∀ y ∈ U, y ≠ x → g y = f y) → U.card ≤ a

/- A minimum identifying subset of a trace is a star. -/
omit [Fintype X] in
lemma identify (ha : starBound C a) {f : X → Bool} (hf : f ∈ C) (S : Finset X) :
    ∃ A ⊆ S, A.card ≤ a ∧
      ∀ g ∈ C, (∀ y ∈ A, g y = f y) → ∀ y ∈ S, g y = f y := by
  let P (A : Finset X) := ∀ g ∈ C, (∀ y ∈ A, g y = f y) → ∀ y ∈ S, g y = f y
  let U := S.powerset.filter P
  have u : S ∈ U := mem_filter.mpr ⟨mem_powerset_self _,fun _ _ e => e⟩
  obtain ⟨A,mA,hmin⟩ := exists_min_image U card ⟨S,u⟩
  obtain ⟨As,pA⟩ := mem_filter.mp mA
  refine ⟨A,mem_powerset.mp As,ha f hf A ?_,pA⟩
  intro x hx
  have no : ¬P (A.erase x) := by
    intro pe
    have less := card_erase_lt_of_mem hx
    exact less.not_ge (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr (erase_subset _ _ |>.trans (mem_powerset.mp As)),pe⟩))
  unfold P at no
  push Not at no
  obtain ⟨g,mg,eq,y,my,ny⟩ := no
  refine ⟨g,mg,?_,fun z hz ne => eq z (mem_erase.mpr ⟨ne,hz⟩)⟩
  intro e
  refine ny (pA g mg ?_ y my)
  intro z hz
  by_cases h : z = x
  · exact h.symm ▸ e
  · exact eq z (mem_erase.mpr ⟨h,hz⟩)

lemma choose_inner {n i j : ℕ} (hij : i ≤ j) (hn : i+j ≤ n) :
    n.choose i ≤ n.choose j := by
  have eq : j.choose i = j.choose (j-i) := (Nat.choose_symm hij).symm
  apply le_of_mul_le_mul_right _ (Nat.choose_pos hij)
  rw [Nat.choose_mul hij]
  exact Nat.mul_le_mul_left _ (eq.le.trans (Nat.choose_le_choose _ (by omega)))

/-- At most p compulsory observations. Allow a further b blockers
inside the key. No rule to recover the compulsory part is assumed. -/
def coverByTokens {Y : Type} (H : Set (X → Bool)) (p r b : ℕ)
    (c : Sample X → (X → Bool) → Finset Y) : Prop :=
  ∀ S, real H S → p + r + b + r ≤ S.card →
    ∃ P : Sample X, P ⊆ S ∧ P.card ≤ p ∧
      ∀ K ∈ S.powersetCard (p+r+b), P ⊆ K →
        ∃ h ∈ H, fits h S ∧ (c K h).card ≤ r ∧
          ∃ B : Finset Y, B.card ≤ S.card - (p+r+b) + b ∧ Disjoint (c K h) B ∧
            ∀ g ∈ H, fits g K → Disjoint (c K g) B → fits g S

def longLayer (H : Set (X → Bool)) (k r : ℕ) (q : Kernel X) : Prop :=
  ∀ S, real H S → k+r ≤ S.card → 1 ≤ ∑ K ∈ S.powersetCard k, hit q K S

theorem fromTokens {Y : Type} [Fintype Y] (hH : H.Nonempty) {p b : ℕ}
    {c : Sample X → (X → Bool) → Finset Y} (hc : coverByTokens H p r b c) :
    ∃ q : Kernel X, proper H q ∧ longLayer H (p+r+b) r q := by
  obtain ⟨q,hp,good⟩ := priority hH c
  refine ⟨q,hp,fun S hs large => ?_⟩
  let d := p+r+b
  have ds : d ≤ S.card := by omega
  obtain ⟨P,ps,pd,core⟩ := hc S hs large
  let F := (S \ P).powersetCard (d-P.card)
  let G := F.image (fun U => P ∪ U)
  have mem {U} (hu : U ∈ F) : U ⊆ S \ P ∧ U.card = d-P.card :=
    mem_powersetCard.mp hu
  have inj : Set.InjOn (fun U => P ∪ U) (↑F) := by
    intro U hu V hv eq
    have u := (mem hu).1
    have v := (mem hv).1
    change P ∪ U = P ∪ V at eq
    ext x
    have e : x ∈ P ∪ U ↔ x ∈ P ∪ V := by rw [eq]
    simp only [mem_union] at e
    by_cases xp : x ∈ P
    · exact iff_of_false (fun hx => (mem_sdiff.mp (u hx)).2 xp)
        (fun hx => (mem_sdiff.mp (v hx)).2 xp)
    simpa [xp] using e
  have sz : G.card = (S.card-P.card).choose (d-P.card) := by
    unfold G F
    rw [card_image_iff.mpr inj,card_powersetCard,card_sdiff_of_subset ps]
  have nz : (0 : ℝ) < G.card := by
    rw [sz]
    exact_mod_cast Nat.choose_pos (by omega)
  have kg (K) (hk : K ∈ G) : K ∈ S.powersetCard d ∧ P ⊆ K := by
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hk
    obtain ⟨u,cu⟩ := mem hu
    have dis : Disjoint P U := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (u hy)).2 hx
    refine ⟨mem_powersetCard.mpr ⟨union_subset ps (u.trans sdiff_subset),?_⟩,
      subset_union_left⟩
    rw [card_union_of_disjoint dis,cu]
    omega
  have low (K) (hk : K ∈ G) : (G.card : ℝ)⁻¹ ≤ hit q K S := by
    obtain ⟨km,pk⟩ := kg K hk
    rw [inv_le_iff_one_le_mul₀ nz,mul_comm (hit q K S),sz]
    obtain ⟨h,hm,hf,small,B,bsize,dis,all⟩ := core K km pk
    have cnt : ((c K h).card+B.card).choose (c K h).card ≤
        (S.card-P.card).choose (d-P.card) := by
      have hb : B.card ≤ S.card - d + b := bsize
      refine (add_choose small hb).trans ?_
      rw [show r + (S.card - d + b) = r + b + (S.card - d) by omega,
        show S.card-P.card = d-P.card+(S.card-d) by omega]
      exact (choose_inner (j := r+b) (by omega) (by omega)).trans
        (add_choose (by omega) le_rfl)
    exact (good K S (mem_powersetCard.mp km).1 h hm hf B dis all).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cnt) (hit_nonneg hp K S))
  calc
    1 = ∑ _K ∈ G, (G.card : ℝ)⁻¹ := by rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ nz.ne']
    _ ≤ ∑ K ∈ G, hit q K S := sum_le_sum low
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun K hk => (kg K hk).1)
      (fun K _ _ => hit_nonneg hp K S)

/-- Transmit any dirty observed positions and a set identifying
the clean trace. The latter must be protected against corrections
made by a competing row, even though these positions are in the key. -/
lemma star_tokens (ha : starBound C a) (f : (X → Bool) → X → Bool)
    (hf : ∀ h ∈ H, f h ∈ C ∧ (diff (f h) h).card ≤ r) :
    coverByTokens H (a+r) r a (fun _ h => diff (f h) h) := by
  rintro S ⟨h,mh,fit⟩ _
  let E := diff (f h) h
  let U := S.image Prod.fst \ E
  obtain ⟨A,au,ac,force⟩ := identify ha (hf h mh).1 U
  let P := S.filter fun z => z.1 ∈ A ∪ E
  have ps : P ⊆ S := filter_subset _ _
  have inj : Set.InjOn (@Prod.fst X Bool) (↑P) := by
    rintro ⟨x,b⟩ hx ⟨y,c⟩ hy eq
    change x = y at eq
    subst y
    exact Prod.ext rfl ((fit x b (ps hx)).symm.trans (fit x c (ps hy)))
  have sep : P.image Prod.fst ⊆ A ∪ E := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hz).2
  have pc : P.card ≤ a + r := by
    rw [← card_image_iff.mpr inj]
    exact (card_le_card sep).trans ((card_union_le _ _).trans
      (Nat.add_le_add ac (hf h mh).2))
  refine ⟨P,ps,pc,fun K km pk => ?_⟩
  obtain ⟨ks,kc⟩ := mem_powersetCard.mp km
  let B := (S \ K).image Prod.fst ∪ A
  have bc : B.card ≤ S.card - (a+r+r+a) + a := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ ac)
    exact card_image_le.trans (by rw [card_sdiff_of_subset ks,kc])
  have dis : Disjoint E B := by
    refine disjoint_left.mpr fun x xe xb => ?_
    rcases mem_union.mp xb with rest | ax
    · obtain ⟨⟨y,l⟩,sy,rfl⟩ := mem_image.mp rest
      obtain ⟨zs,zk⟩ := mem_sdiff.mp sy
      exact zk (pk (mem_filter.mpr ⟨zs,mem_union_right _ xe⟩))
    · exact (mem_sdiff.mp (au ax)).2 xe
  refine ⟨h,mh,fit,(hf h mh).2,B,bc,dis,?_⟩
  intro g mg good gd
  have clean (x) (xb : x ∈ B) : g x = f g x := by
    by_contra bad
    exact disjoint_left.mp gd (mem_filter.mpr ⟨mem_univ x,bad⟩) xb
  have orig (x) (xu : x ∈ U) : h x = f h x := by
    by_contra bad
    exact (mem_sdiff.mp xu).2 (mem_filter.mpr ⟨mem_univ x,bad⟩)
  have agree : ∀ x ∈ U, f g x = f h x := by
    apply force _ (hf g mg).1
    intro x xa
    obtain ⟨⟨y,l⟩,ys,rfl⟩ := mem_image.mp (mem_sdiff.mp (au xa)).1
    have yk := pk (mem_filter.mpr ⟨ys,mem_union_left E xa⟩)
    exact (clean _ (mem_union_right _ xa)).symm.trans
      ((good _ _ yk).trans ((fit _ _ ys).symm.trans (orig _ (au xa))))
  intro x l xl
  by_cases xk : (x,l) ∈ K
  · exact good x l xk
  have ux : x ∈ U := mem_sdiff.mpr ⟨mem_image_of_mem _ xl,
    fun ex => xk (pk (mem_filter.mpr ⟨xl,mem_union_right _ ex⟩))⟩
  have xb : x ∈ B := mem_union_left _ (mem_image_of_mem Prod.fst (mem_sdiff.mpr ⟨xl,xk⟩))
  exact (clean x xb).trans ((agree x ux).trans ((orig x ux).symm.trans (fit _ _ xl)))

/-- Any long-layer estimate from a consistent law extends to all
sample sizes, since a shorter sample can transmit itself. -/
lemma discount {k : ℕ} {q : Kernel X} (hq : proper H q) (law : longLayer H k r q)
    {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) {S} (hs : real H S) :
    z^(k+r) ≤ ∑ K ∈ S.powerset, z^K.card * hit q K S := by
  have key : ∃ i ≤ k+r, 1 ≤ ∑ K ∈ S.powersetCard i, hit q K S := by
    by_cases h : k+r ≤ S.card
    · exact ⟨k,by omega,law S hs h⟩
    refine ⟨S.card,by omega,?_⟩
    rw [powersetCard_self,sum_singleton]
    unfold hit
    rw [← hq.2.1 S]
    refine sum_le_sum fun f _ => ?_
    split
    · exact le_rfl
    next fail =>
      exact le_of_not_gt fun pos => fail ((hq.2.2 S f pos).2 hs)
  obtain ⟨i,le,hi⟩ := key
  calc
    _ ≤ z^i := pow_le_pow_of_le_one hz.le hz1 le
    _ = z^i * 1 := (mul_one _).symm
    _ ≤ z^i * (∑ K ∈ S.powersetCard i, hit q K S) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = ∑ K ∈ S.powersetCard i, z^K.card * hit q K S := by
      rw [mul_sum]
      exact sum_congr rfl fun K hk => by rw [(mem_powersetCard.mp hk).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg
      (fun K hk => mem_powerset.mpr (mem_powersetCard.mp hk).1)
      (fun K _ _ => mul_nonneg (pow_nonneg hz.le _) (hit_nonneg hq K S))

theorem near_stars (hH : H.Nonempty) (ha : starBound C a)
    (close : ∀ h ∈ H, ∃ g ∈ C, (diff g h).card ≤ r) :
    ∃ q : Kernel X, proper H q ∧ longLayer H (2*(a+r)) r q ∧
      ∀ z : ℝ, 0 < z → z ≤ 1 → ∀ S, real H S →
        z^(2*a+3*r) ≤ ∑ K ∈ S.powerset, z^K.card * hit q K S := by
  choose! f hf using close
  obtain ⟨q,hp,layer⟩ := fromTokens hH (star_tokens ha f hf)
  rw [show a+r+r+a=2*(a+r) by omega] at layer
  refine ⟨q,hp,layer,fun z hz hz1 S hs => ?_⟩
  rw [show 2*a+3*r=2*(a+r)+r by omega]
  exact discount hp layer hz hz1 hs

end StarPerturbation

theorem Conjectures.SampleCompression.ProperStarNeighborhood : (by
  classical
  let Sample (X : Type) := Finset (X × Bool)
  let fits {X : Type} (f : X → Bool) (S : Sample X) : Prop :=
    ∀ x b, (x,b) ∈ S → f x = b
  let ok {X : Type} (H : Set (X → Bool)) (S : Sample X) : Prop :=
    ∃ f ∈ H, fits f S
  let star {X : Type} (C : Set (X → Bool)) (a : ℕ) : Prop :=
    ∀ f ∈ C, ∀ U : Finset X, (∀ x ∈ U, ∃ g ∈ C, g x ≠ f x ∧
      ∀ y ∈ U, y ≠ x → g y = f y) → U.card ≤ a
  exact ∀ (X : Type) [Fintype X] (C H : Set (X → Bool)) (a r : ℕ),
    H.Nonempty → star C a →
    (∀ h ∈ H, ∃ g ∈ C, (Finset.univ.filter fun x => h x ≠ g x).card ≤ r) →
    let k := 2 * (a+r)
    ∃ q : Sample X → (X → Bool) → ℝ,
      (∀ T f, 0 ≤ q T f) ∧ (∀ T, (∑ f, q T f) = 1) ∧
      (∀ T f, 0 < q T f → f ∈ H ∧ (ok H T → fits f T)) ∧
      ∀ S, ok H S → k+r ≤ S.card →
        1 ≤ ∑ T ∈ S.powersetCard k, ∑ f, if fits f S then q T f else 0) := by
  dsimp only
  intro X _ C H a r hH ha close
  obtain ⟨q,hq,hl,_⟩ := StarPerturbation.near_stars
    (X := X) (C := C) (a := a) (r := r) hH ha close
  refine ⟨q,hq.1,hq.2.1,hq.2.2,?_⟩
  intro S hs large
  refine (hl S hs large).trans_eq ?_
  refine Finset.sum_congr rfl fun T _ => ?_
  unfold StarPerturbation.hit
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hf : StarPerturbation.fits f S
  · exact (ite_eq_left hf).trans (ite_eq_left hf).symm
  · exact (ite_eq_right hf).trans (ite_eq_right hf).symm
