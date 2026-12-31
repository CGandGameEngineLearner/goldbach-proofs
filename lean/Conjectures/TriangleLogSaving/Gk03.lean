import Mathlib

namespace GK1362

noncomputable def bit (T : Finset ℕ) (u : ℤ) : ℤ :=
  if ∃ i ∈ T, (i:ℤ) = u then 1 else 0

def row (P Q : Finset ℕ) (d x : ℕ) : ℤ :=
  ((P.filter fun p => Nat.dist p x = d).card : ℤ) -
    ((Q.filter fun q => Nat.dist q x = d).card : ℤ)

private theorem cardbit (T : Finset ℕ) (u : ℤ) :
    ((T.filter fun (p : ℕ) => (p:ℤ)=u).card : ℤ) = bit T u := by
  classical
  unfold bit
  split
  · rename_i h
    obtain ⟨p,hp,rfl⟩ := h
    have e : (T.filter fun (i : ℕ) => (i : ℤ) = p) = {p} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_singleton, Int.ofNat_inj]
      grind
    rw [e]
    simp
  · rename_i h
    have e : (T.filter fun (i : ℕ) => (i : ℤ) = u) = ∅ := by
      exact Finset.eq_empty_of_forall_notMem fun i hi =>
        h ⟨i,(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩
    rw [e]
    simp

private theorem distcard (T : Finset ℕ) (d x : ℕ) (hd : 0 < d) :
    ((T.filter fun p => Nat.dist p x = d).card:ℤ) =
      bit T (x+d) + bit T ((x:ℤ)-d) := by
  rw [← cardbit, ← cardbit]
  let A := T.filter fun (p : ℕ) => (p:ℤ) = (x:ℤ) + d
  let B := T.filter fun (p : ℕ) => (p:ℤ) = (x:ℤ) - d
  have dis : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro i hi hj
    have := (Finset.mem_filter.mp hi).2
    have := (Finset.mem_filter.mp hj).2
    omega
  have e : (T.filter fun p => Nat.dist p x = d) = A ∪ B := by
    ext i
    simp only [A,B,Finset.mem_filter,Finset.mem_union]
    unfold Nat.dist
    constructor
    · rintro ⟨hit,he⟩
      by_cases h : i ≤ x
      · exact Or.inr ⟨hit, by omega⟩
      · exact Or.inl ⟨hit, by omega⟩
    · rintro (⟨h,e⟩|⟨h,e⟩) <;> exact ⟨h, by omega⟩
  rw [e,Finset.card_union_of_disjoint dis,Nat.cast_add]

theorem rowbit (P Q : Finset ℕ) (d x : ℕ) (hd : 0 < d) :
    row P Q d x = bit P (x+d) - bit Q (x+d) +
      (bit P ((x:ℤ)-d) - bit Q ((x:ℤ)-d)) := by
  unfold row
  rw [distcard P d x hd,distcard Q d x hd]
  ring

theorem absent {n : ℕ} (T : Finset ℕ) (h : T ⊆ Finset.Icc 0 n)
    (x : ℤ) (hx : x < 0 ∨ n < x) : bit T x = 0 := by
  unfold bit
  split
  · rename_i h'
    obtain ⟨i,hi,rfl⟩ := h'
    have := (Finset.mem_Icc.mp (h hi)).2
    omega
  · rfl

theorem shift (P Q : Finset ℕ) (s : ℤ)
    (hs : ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) (t : ℤ) :
    bit P (t-s) = bit Q t := by
  have e : (∃ p ∈ P, (p:ℤ) = t-s) ↔ ∃ q ∈ Q, (q:ℤ) = t := by
    convert hs t using 1 <;> constructor
    all_goals rintro ⟨x,hx,e⟩; exact ⟨x,hx,by omega⟩
  unfold bit
  simp only [e]

set_option maxHeartbeats 1700000 in
theorem single (P Q : Finset ℕ) (n x p : ℕ) (hb : P ∪ Q ⊆ Finset.Icc 0 n)
    (hx : x ≤ n) (hxo : x ∉ P ∪ Q) (hp : p.Prime)
    (s : ℤ) (hzero : s ≠ 0) (hs : ∀ z : ℤ, (∃ i ∈ P, z = (i:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ))
    (hr : ∀ d ∈ Finset.Icc 1 n, (p:ℤ) ∣ row P Q d x) :
    ∀ d ∈ Finset.Icc 1 n, row P Q d x = 0 := by
  classical
  let g (t : ℤ) := bit P (x+t) - bit Q ((x:ℤ)-t)
  have out (t : ℤ) (ht : t < -(n:ℤ) ∨ (n:ℤ) < t) : g t = 0 := by
    unfold g
    rw [absent P (Finset.subset_union_left.trans hb) _ (by omega),
      absent Q (Finset.subset_union_right.trans hb) _ (by omega),sub_zero]
  have diff (t : ℤ) : g t - g (t-s) = g t + g (-t) := by
    unfold g
    rw [show (x:ℤ) + (t-s) = x+t-s by ring,shift P Q s hs,
      ← shift P Q s hs (x-(t-s)),show (x:ℤ) - (t-s) - s = x + -t by ring,
      show (x:ℤ) - -t = x + t by ring]
    ring
  have div (t : ℤ) (ht : -(n:ℤ) ≤ t ∧ t ≤ n) : (p:ℤ) ∣ g t + g (-t) := by
    by_cases hz : t = 0
    · have e : bit P x = 0 := by
        simp [bit,show x ∉ P from fun h => hxo (Finset.mem_union_left _ h)]
      have e' : bit Q x = 0 := by
        simp [bit,show x ∉ Q from fun h => hxo (Finset.mem_union_right _ h)]
      simp [hz,g,e,e']
    have he := hr t.natAbs (Finset.mem_Icc.mpr (by omega))
    rw [rowbit _ _ _ _ (by omega)] at he
    unfold g
    rcases lt_or_gt_of_ne hz with hn|hn
    · rw [show (t.natAbs:ℤ) = -t by omega] at he
      rw [show (x:ℤ) - -t = x + t by ring,show (x:ℤ) + -t = x-t by ring] at he ⊢
      apply (Int.dvd_iff_emod_eq_zero.mpr)
      apply (Eq.trans _ (Int.dvd_iff_emod_eq_zero.mp he))
      apply congrArg (fun a : ℤ => a % (p:ℤ))
      ring
    · rw [show (t.natAbs:ℤ) = t by omega] at he
      rw [show (x:ℤ) - -t = x + t by ring,show (x:ℤ) + -t = x-t by ring]
      apply (Int.dvd_iff_emod_eq_zero.mpr)
      apply (Eq.trans _ (Int.dvd_iff_emod_eq_zero.mp he))
      apply congrArg (fun a : ℤ => a % (p:ℤ))
      ring
  have zg (t : ℤ) : g t = 0 := by
    by_contra ht
    let S := (Finset.Icc (-(n:ℤ)) n).filter fun a => g a ≠ 0
    have mem (u : ℤ) (hu : g u ≠ 0) : u ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_,hu⟩
      by_contra h
      exact hu (out u (by omega))
    obtain ⟨u,hu,hm⟩ := Finset.exists_max_image S (fun z => -(z*s)) ⟨t,mem _ ht⟩
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hu
    have hu' : g (u-s) ≠ 0 := by
      intro hz
      have hh := div u (Finset.mem_Icc.mp h1)
      rw [←diff,hz,sub_zero] at hh
      have ha : (p:ℤ) ∣ |g u| := by
        rcases le_total 0 (g u) with he|he
        · rwa [abs_of_nonneg he]
        · rwa [abs_of_nonpos he,dvd_neg]
      have h3 := Int.le_of_dvd (show 0 < |g u| from abs_pos.mpr h2) ha
      have h4 := hp.two_le
      unfold g bit at h3
      split_ifs at h3 <;> norm_num at h3 <;> omega
    have := hm _ (mem _ hu')
    nlinarith [sq_pos_of_ne_zero hzero]
  intro d hd
  rw [rowbit P Q d x (Finset.mem_Icc.mp hd).1]
  have ha := zg d
  have hb := zg (-d)
  simp only [g,sub_neg_eq_add,←sub_eq_add_neg] at ha hb
  omega
end GK1362
namespace GK1362
set_option maxHeartbeats 1600000 in
theorem extreme (P Q S : Finset ℕ) (n p a b : ℕ) (z : ℕ → ℤ)
    (ha : a < b) (hb : b ≤ n) (hI : P ∪ Q ⊆ Finset.Icc a b)
    (hS : S.Nonempty) (hX : S ⊆ Finset.Icc 0 n)
    (hpair : ∃ x ∈ S, ∃ y ∈ S, x ≠ y)
    (hnd : ∀ x ∈ S, ¬ (p:ℤ) ∣ z x)
    (hrow : ∀ d ∈ Finset.Icc 1 n, (p:ℤ) ∣ ∑ x ∈ S, row P Q d x * z x)
    (hop : let g := fun x : ℤ => bit P x - bit Q x
           (g a = 1 ∧ g b = -1) ∨ (g a = -1 ∧ g b = 1)) :
    ∃ l ∈ S, ∃ r ∈ S, l < r ∧ S ⊆ Finset.Icc l r ∧ l+r = a+b ∧ (p:ℤ) ∣ (z l - z r) := by
  classical
  let l := S.min' hS
  let r := S.max' hS
  have hl : l ∈ S := S.min'_mem hS
  have hr : r ∈ S := S.max'_mem hS
  have bnd (x) (hx : x ∈ S) : l ≤ x ∧ x ≤ r :=
    ⟨S.min'_le x hx,S.le_max' x hx⟩
  have lr : l < r := by
    obtain ⟨x,hx,y,hy,ne⟩ := hpair
    have := bnd x hx
    have := bnd y hy
    omega
  let d := max (r-a) (b-l)
  have hd : 0 < d := by unfold d; omega
  have dn : d ≤ n := by
    have := (Finset.mem_Icc.mp (hX hr)).2
    unfold d
    omega
  let g := fun u : ℤ => bit P u - bit Q u
  have zero (u : ℤ) (hu : u < a ∨ b < u) : g u = 0 := by
    have absent' (T : Finset ℕ) (ht : T ⊆ P ∪ Q) : bit T u = 0 := by
      unfold bit
      split
      · rename_i H
        obtain ⟨i,hi,rfl⟩ := H
        have := Finset.mem_Icc.mp (hI (ht hi))
        omega
      · rfl
    unfold g
    rw [absent' _ Finset.subset_union_left,absent' _ Finset.subset_union_right,sub_zero]
  have col (x) (hx : x ∈ S) :
      row P Q d x * z x =
        (if x=l then (if l+d=b then g b*z l else 0) else 0) +
        (if x=r then (if a+d=r then g a*z r else 0) else 0) := by
    have bx := bnd _ hx
    rw [rowbit _ _ _ _ hd, add_mul]
    congr 1
    · change g (x+d)*z x = _
      split_ifs with h1 h2
      · subst x; rw [← Nat.cast_add,h2]
      · rw [zero _ (Or.inr (by unfold d at *; omega)),zero_mul]
      · rw [zero _ (Or.inr (by unfold d at *; omega)),zero_mul]
    · change g ((x:ℤ)-d)*z x = _
      split_ifs with h1 h2
      · subst x; rw [show (r:ℤ)-d=a by omega]
      · rw [zero _ (Or.inl (by unfold d at *; omega)),zero_mul]
      · rw [zero _ (Or.inl (by unfold d at *; omega)),zero_mul]
  have h := hrow d (Finset.mem_Icc.mpr ⟨hd,dn⟩)
  rw [Finset.sum_congr rfl col,Finset.sum_add_distrib] at h
  simp only [Finset.sum_ite_eq',hl,hr,ite_true] at h
  refine ⟨l,hl,r,hr,lr,fun x hx => Finset.mem_Icc.mpr (bnd _ hx),?_⟩
  change (g a = 1 ∧ g b = -1) ∨ (g a = -1 ∧ g b = 1) at hop
  have h1 := hnd _ hl
  have h2 := hnd _ hr
  rcases hop with ⟨ea,eb⟩|⟨ea,eb⟩ <;>
    rw [ea,eb] at h <;> split_ifs at h <;>
    simp only [one_mul,neg_mul,zero_add,add_zero] at h
  · exact ⟨by omega, by rw [show z l - z r = -(-z l + z r) by ring]; exact dvd_neg.mpr h⟩
  · exact (h1 (dvd_neg.mp h)).elim
  · exact (h2 h).elim
  · unfold d at *; omega
  · exact ⟨by omega,by simpa only [sub_eq_add_neg] using h⟩
  · exact (h1 h).elim
  · exact (h2 (dvd_neg.mp h)).elim
  · unfold d at *; omega
end GK1362
namespace GK1362

theorem opp (P Q : Finset ℕ) (a b : ℕ) (ha : a ∈ P ∪ Q) (hb : b ∈ P ∪ Q)
    (hI : P ∪ Q ⊆ Finset.Icc a b) (s : ℤ) (hne : s ≠ 0)
    (hs : ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) :
    let g := fun x : ℤ => bit P x - bit Q x
    (g a = 1 ∧ g b = -1) ∨ (g a = -1 ∧ g b = 1) := by
  intro g
  have fwd {x : ℕ} (h : x ∈ P) : (a:ℤ) ≤ x+s ∧ (x:ℤ)+s ≤ b := by
    obtain ⟨q,hq,e⟩ := (hs (x+s)).mp ⟨x,h,rfl⟩
    have h' := Finset.mem_Icc.mp (hI (Finset.mem_union_right _ hq))
    omega
  have rev {x : ℕ} (h : x ∈ Q) : (a:ℤ) ≤ x-s ∧ (x:ℤ)-s ≤ b := by
    obtain ⟨p,hp,e⟩ := (hs x).mpr ⟨x,h,rfl⟩
    have h' := Finset.mem_Icc.mp (hI (Finset.mem_union_left _ hp))
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · have na : a ∉ P := fun he => by have := fwd he; omega
    have nb : b ∉ Q := fun he => by have := rev he; omega
    have qa := (Finset.mem_union.mp ha).resolve_left na
    have pb := (Finset.mem_union.mp hb).resolve_right nb
    right
    simp [g,bit,na,nb,qa,pb]
  · have na : a ∉ Q := fun he => by have := rev he; omega
    have nb : b ∉ P := fun he => by have := fwd he; omega
    have pa := (Finset.mem_union.mp ha).resolve_right na
    have qb := (Finset.mem_union.mp hb).resolve_left nb
    left
    simp [g,bit,na,nb,pa,qb]

end GK1362
namespace GK1362
open Filter Topology

private theorem perturb (H : Finset ℕ) (w u : ℕ → ℝ)
    (hw : ∀ i ∈ H, 0 < w i ∧ w i < 1) :
    ∃ t : ℝ, 0 < t ∧ ∀ i ∈ H, (0 < w i + t * u i ∧ w i + t * u i < 1) ∧
      (0 < w i - t * u i ∧ w i - t * u i < 1) := by
  have key : ∀ᶠ t : ℝ in 𝓝 0, ∀ i : H, (0 < w i + t * u i ∧ w i + t * u i < 1) ∧
      (0 < w i - t * u i ∧ w i - t * u i < 1) := by
    apply eventually_all.mpr
    intro i
    have plus : ContinuousAt (fun t : ℝ => w i + t * u i) 0 := by fun_prop
    have minus : ContinuousAt (fun t : ℝ => w i - t * u i) 0 := by fun_prop
    have hl := hw i i.property
    have e1 : ∀ᶠ t : ℝ in 𝓝 0, w i + t * u i ∈ Set.Ioo (0:ℝ) 1 :=
      plus.eventually (isOpen_Ioo.eventually_mem (by simpa using hl))
    have e2 : ∀ᶠ t : ℝ in 𝓝 0, w i - t * u i ∈ Set.Ioo (0:ℝ) 1 :=
      minus.eventually (isOpen_Ioo.eventually_mem (by simpa using hl))
    exact e1.and e2
  obtain ⟨t,ht,h⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin :
      ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioi 0).and (key.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t,ht,fun i hi => h ⟨i,hi⟩⟩

private theorem extend (J E H : Finset ℕ) (M : ℕ → ℕ → ℝ) (he : H ⊆ E)
    (ind : ∀ u : ℕ → ℝ, (∀ d ∈ J, ∑ x ∈ H, M d x * u x = 0) → ∀ x ∈ H, u x = 0) :
    let recover := fun F : Finset ℕ => ∀ w : ℕ → ℝ,
      (∀ x ∈ F, w x = 0) → (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0) →
      ∀ x ∈ E, w x = 0
    ∃ F ⊆ E, Disjoint F H ∧ recover F ∧ (∀ G ⊆ E, recover G → F.card ≤ G.card) := by
  classical
  intro recover
  let v : ℕ → J → ℝ := fun x d => M d.val x
  have sums (S : Finset ℕ) (u : ℕ → ℝ) :
      (∑ x ∈ S, u x • v x = 0) ↔ ∀ d ∈ J, ∑ x ∈ S, M d x * u x = 0 := by
    constructor
    · intro h d hd
      simpa only [Finset.sum_apply, Pi.smul_apply, v, smul_eq_mul, mul_comm, Pi.zero_apply]
        using congrFun h ⟨d,hd⟩
    · intro h
      funext d
      simpa only [Finset.sum_apply, Pi.smul_apply, v, smul_eq_mul, mul_comm, Pi.zero_apply]
        using h d d.property
  have li : LinearIndepOn ℝ v H :=
    linearIndepOn_finset_iff.mpr fun u h => ind u ((sums _ _).mp h)
  have sub : (H : Set ℕ) ⊆ E := he
  let A := li.extend sub
  have fin : A.Finite := E.finite_toSet.subset (li.extend_subset sub)
  let B := fin.toFinset
  have eb : (B : Set ℕ) = A := fin.coe_toFinset
  have hb : H ⊆ B := fun _ h => fin.mem_toFinset.mpr (li.subset_extend sub h)
  have be : B ⊆ E := fun _ h => li.extend_subset sub (fin.mem_toFinset.mp h)
  have lb : LinearIndepOn ℝ v B := by rw [eb]; exact li.linearIndepOn_extend sub
  refine ⟨E \ B, Finset.sdiff_subset, Finset.disjoint_left.mpr
    (fun x h hx => (Finset.mem_sdiff.mp h).2 (hb hx)), ?_, ?_⟩
  · intro u hu hz x hx
    by_cases h : x ∈ B
    · apply linearIndepOn_finset_iff.mp lb u _ x h
      rw [sums]
      intro d hd
      rw [Finset.sum_subset be]
      · exact hz d hd
      · intro i hi hn
        rw [hu _ (Finset.mem_sdiff.mpr ⟨hi,hn⟩), mul_zero]
    · exact hu x (Finset.mem_sdiff.mpr ⟨hx,h⟩)
  intro G hg recG
  have lg : LinearIndepOn ℝ v (E \ G : Finset ℕ) := by
    apply linearIndepOn_finset_iff.mpr
    intro u hu x hx
    let f := fun x => if x ∈ G then (0:ℝ) else u x
    have ec (i : ℕ) (hi : i ∈ E \ G) : f i = u i := ite_eq_right (Finset.mem_sdiff.mp hi).2
    rw [← ec x hx]
    apply recG f (fun i hi => ite_eq_left hi) _ x (Finset.mem_sdiff.mp hx).1
    intro d hd
    rw [← (sums _ _).mp hu d hd]
    symm
    calc
      _ = ∑ i ∈ E \ G, M d i * f i :=
        Finset.sum_congr rfl fun i hi => by rw [ec _ hi]
      _ = _ := Finset.sum_subset Finset.sdiff_subset (fun i hi hn => by
        have hh : i ∈ G := by by_contra h; exact hn (Finset.mem_sdiff.mpr ⟨hi,h⟩)
        simp [f, hh])
  have card (S : Finset ℕ) (hs : LinearIndepOn ℝ v S) :
      Module.finrank ℝ (Submodule.span ℝ (v '' (S : Set ℕ))) = S.card := by
    rw [Set.image_eq_range]
    exact (finrank_span_eq_card (show LinearIndependent ℝ (fun i : S => v i) from hs)).trans
      (Fintype.card_coe _)
  have hspan : Submodule.span ℝ (v '' (E : Set ℕ)) = Submodule.span ℝ (v '' (B : Set ℕ)) := by
    rw [eb]
    exact (li.span_image_extend_eq_span_image sub).symm
  have cmp : (E \ G).card ≤ B.card := by
    rw [← card _ lg, ← card _ lb, ← hspan]
    exact Submodule.finrank_mono (Submodule.span_mono
      (Set.image_mono (show ((E \ G : Finset ℕ) : Set ℕ) ⊆ E from Finset.sdiff_subset)))
  rw [Finset.card_sdiff_of_subset be]
  rw [Finset.card_sdiff_of_subset hg] at cmp
  omega

theorem front (J E : Finset ℕ) (M : ℕ → ℕ → ℝ) :
    let valid := fun w : ℕ → ℝ =>
      (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
    let recover := fun F : Finset ℕ => ∀ w : ℕ → ℝ,
      (∀ x ∈ F, w x = 0) → (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0) → ∀ x ∈ E, w x = 0
    ∀ w : ℕ → ℝ, valid w →
    (∀ u v : ℕ → ℝ, valid u → valid v → (∀ x ∈ E, u x + v x = 2*w x) →
      ∀ x ∈ E, u x = v x) →
    let H := E.filter fun x => 0 < w x ∧ w x < 1
    (∀ u : ℕ → ℝ, (∀ d ∈ J, ∑ x ∈ H, M d x * u x = 0) → ∀ x ∈ H, u x = 0) ∧
    (∃ F ⊆ E, Disjoint F H ∧ recover F ∧ (∀ G ⊆ E, recover G → F.card ≤ G.card)) := by
  classical
  intro valid recover w hw he H
  have sub : H ⊆ E := Finset.filter_subset _ _
  suffices ind : ∀ u : ℕ → ℝ, (∀ d ∈ J, ∑ x ∈ H, M d x * u x = 0) → ∀ x ∈ H, u x = 0 from
    ⟨ind, extend J E H M sub ind⟩
  intro u hu
  obtain ⟨t,ht,h⟩ := perturb H w u (fun i hi => (Finset.mem_filter.mp hi).2)
  let g := fun i => if i ∈ H then u i else 0
  have hz (d : ℕ) (hd : d ∈ J) : ∑ x ∈ E, M d x * (t * g x) = 0 := by
    rw [← Finset.sum_subset sub (fun i _ hi => by simp [g,hi])]
    convert congrArg (t * ·) (hu d hd) using 1
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [g, ite_eq_left hi]
      ring
    · simp
  have v1 : valid (fun x => w x + t * g x) := by
    constructor
    · intro i hi
      by_cases x : i ∈ H
      · simpa only [g, ite_eq_left x] using And.intro (h i x).1.1.le (h i x).1.2.le
      · simpa [g,x] using hw.1 _ hi
    · intro d hd
      simp only [mul_add, Finset.sum_add_distrib,hw.2 d hd,hz d hd,zero_add]
  have v2 : valid (fun x => w x - t * g x) := by
    constructor
    · intro i hi
      by_cases x : i ∈ H
      · simpa only [g, ite_eq_left x] using And.intro (h i x).2.1.le (h i x).2.2.le
      · simpa [g,x] using hw.1 _ hi
    · intro d hd
      simp only [mul_sub, Finset.sum_sub_distrib,hw.2 d hd,hz d hd,sub_zero]
  intro i hi
  have eq := he _ _ v1 v2 (fun i _ => by ring) i (sub hi)
  simp only [g,ite_eq_left hi] at eq
  exact (mul_eq_zero.mp (show t * u i = 0 by linarith)).resolve_left ht.ne'

end GK1362
namespace GK1362
set_option maxHeartbeats 1100000 in
theorem denom (E J : Finset ℕ) (M : ℕ → ℕ → ℝ) (C : ℕ → ℕ → ℤ)
    (hC : ∀ d x, (C d x : ℝ) = M d x) (w : ℕ → ℝ)
    (hw : (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0))
    (q : ℕ) (hq : 1 < q) (hmin : ∀ r : ℕ, 0 < r → (∀ x ∈ E, ∃ t : ℤ, (r:ℝ)*w x = (t:ℝ)) → q ≤ r)
    (z : ℕ → ℤ) (hz : ∀ x ∈ E, (q:ℝ)*w x = (z x:ℝ))
    (p : ℕ) (hp : p.Prime) (hd : p ∣ q) :
    let S := E.filter fun x => ¬ (p:ℤ) ∣ z x
    let H := E.filter fun x => 0 < w x ∧ w x < 1
    let Z := fun t : ℝ => ∃ a : ℤ, t = (a:ℝ)
    let saturate := fun F : Finset ℕ => ∀ w : ℕ → ℝ,
      (∀ x ∈ F, Z (w x)) → (∀ d ∈ J, Z (∑ x ∈ E, M d x * w x)) → ∀ x ∈ E, Z (w x)
    S.Nonempty ∧ S ⊆ H ∧ (∀ d ∈ J, (p:ℤ) ∣ ∑ x ∈ S, C d x * z x) ∧
      (∀ F ⊆ E, saturate F → (F ∩ S).Nonempty) := by
  classical
  intro S H Z sat
  obtain ⟨r,hr⟩ := hd
  have hp' := hp.one_lt
  have hr' : 0 < r := Nat.pos_of_ne_zero (by intro eq;rw [eq,mul_zero] at hr; omega)
  have hlt : r < q := by rw [hr];exact lt_mul_of_one_lt_left hr' hp'
  have notden : ¬ ∀ x ∈ E, Z ((r:ℝ)*w x) := fun h => hlt.not_ge (hmin r hr' h)
  have hZ (x : ℕ) (hx : x ∈ E) (hx' : x ∉ S) : Z ((r:ℝ)*w x) := by
    have h : (p:ℤ) ∣ z x := by by_contra hh;exact hx' (Finset.mem_filter.mpr ⟨hx,hh⟩)
    obtain ⟨a,ha⟩ := h
    refine ⟨a,mul_left_cancel₀ (show (p:ℝ) ≠ 0 by positivity) ?_⟩
    have e := hz x hx
    rw [hr,ha,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_assoc] at e
    exact e
  refine ⟨?_,?_,?_,?_⟩
  · by_contra he
    exact notden (fun x hx => hZ x hx (fun h => he ⟨x,h⟩))
  · intro x hx
    obtain ⟨h,hn⟩ := Finset.mem_filter.mp hx
    obtain ⟨h1,h2⟩ := hw.1 x h
    have he := hz x h
    refine Finset.mem_filter.mpr ⟨h,lt_of_le_of_ne h1 ?_,lt_of_le_of_ne h2 ?_⟩
    · intro e
      rw [← e,mul_zero] at he
      have ez : z x = 0 := by exact_mod_cast he.symm
      exact hn (ez.symm ▸ dvd_zero _)
    · intro e
      rw [e,mul_one] at he
      have ez : z x = (q:ℤ) := by exact_mod_cast he.symm
      rw [ez,hr,Nat.cast_mul] at hn
      exact hn (dvd_mul_right _ _)
  · intro d h
    have eq : (∑ x ∈ E, C d x * z x) = 0 := by
      suffices e : ∑ x ∈ E, (C d x:ℝ) * z x = 0 by exact_mod_cast e
      calc
        _ = (q:ℝ) * ∑ x ∈ E, M d x * w x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [hC,← hz x hx]
          ring
        _ = 0 := by rw [hw.2 d h,mul_zero]
    rw [← Finset.sum_sdiff (show S ⊆ E from Finset.filter_subset _ _)] at eq
    rw [eq_neg_of_add_eq_zero_right eq]
    apply dvd_neg.mpr
    refine Finset.dvd_sum fun x hx => dvd_mul_of_dvd_right ?_ _
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hx
    by_contra hn
    exact h2 (Finset.mem_filter.mpr ⟨h1,hn⟩)
  · intro F hF hs
    by_contra hn
    refine notden (hs (fun x => r*w x) (fun x hx => hZ x (hF hx) (fun h => hn ⟨x,Finset.mem_inter.mpr ⟨hx,h⟩⟩)) ?_)
    intro d h
    refine ⟨0,?_⟩
    rw [Int.cast_zero,← mul_zero (r:ℝ),← hw.2 d h,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
end GK1362
set_option maxHeartbeats 2200000 in
theorem Conjectures.TriangleLogSaving.Gk03 : (open scoped Classical in
∀ n : ℕ, ∀ P Q E : Finset ℕ, P ∪ Q ∪ E ⊆ Finset.Icc 0 n →
 Disjoint P Q → Disjoint (P ∪ Q) E → P.Nonempty → P.card = Q.card →
(∃ s : ℤ, s ≠ 0 ∧ ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) →
∀ a b : ℕ, a < b → a ∈ P ∪ Q → b ∈ P ∪ Q → P ∪ Q ⊆ Finset.Icc a b →
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let C := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℤ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℤ)
let valid := fun w : ℕ → ℝ =>
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
let Z := fun t : ℝ => ∃ a : ℤ, t = (a:ℝ)
let recover := fun F : Finset ℕ => ∀ w : ℕ → ℝ,
  (∀ x ∈ F, w x = 0) → (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0) →
  ∀ x ∈ E, w x = 0
let saturate := fun F : Finset ℕ => ∀ w : ℕ → ℝ,
  (∀ x ∈ F, Z (w x)) → (∀ d ∈ J, Z (∑ x ∈ E, M d x * w x)) →
  ∀ x ∈ E, Z (w x)
∀ w : ℕ → ℝ, valid w →
 (∀ u v : ℕ → ℝ, valid u → valid v → (∀ x ∈ E, u x + v x = 2*w x) →
      ∀ x ∈ E, u x = v x) →
let den := fun q : ℕ => ∀ x ∈ E, ∃ t : ℤ, (q:ℝ)*w x = (t:ℝ)
∀ q : ℕ, 1 < q → den q → (∀ r : ℕ, 0 < r → den r → q ≤ r) →
∀ z : ℕ → ℤ, (∀ x ∈ E, (q:ℝ)*w x = (z x:ℝ)) →
let H := E.filter fun x => 0 < w x ∧ w x < 1
(∀ u : ℕ → ℝ, (∀ d ∈ J, ∑ x ∈ H, M d x * u x = 0) → ∀ x ∈ H, u x = 0) ∧
(∃ F ⊆ E, Disjoint F H ∧ recover F ∧ (∀ G ⊆ E, recover G → F.card ≤ G.card)) ∧
∀ p : ℕ, p.Prime → p ∣ q →
 let S := E.filter fun x => ¬ (p:ℤ) ∣ z x
 S ⊆ H ∧ (∀ d ∈ J, (p:ℤ) ∣ ∑ x ∈ S, C d x * z x) ∧
 (∀ F ⊆ E, saturate F → (F ∩ S).Nonempty) ∧
 ∃ l ∈ S, ∃ r ∈ S, l < r ∧ S ⊆ Finset.Icc l r ∧ l+r = a+b ∧ (p:ℤ) ∣ (z l - z r)) := by
  classical
  intro n P Q E hb _ hdis _ _ hs a b hab ha hB hI M J C valid Z recover sat w hw he den
    q hq _ hmin z hz H
  obtain ⟨hfree,hrec⟩ := GK1362.front J E M w hw he
  refine ⟨hfree,hrec,?_⟩
  intro p hp hd S
  have hC (d x : ℕ) : (C d x : ℝ) = M d x := by simp only [C,M,Int.cast_sub,Int.cast_natCast]
  obtain ⟨hsne,hsub,hrow,hsat⟩ := GK1362.denom E J M C hC w hw q hq hmin z hz p hp hd
  refine ⟨hsub,hrow,hsat,?_⟩
  obtain ⟨s,hn,ht⟩ := hs
  have hX (x : ℕ) (hx : x ∈ S) : x ∈ E := (Finset.mem_filter.mp hx).1
  have hP (x : ℕ) (hx : x ∈ S) : ¬(p:ℤ) ∣ z x := (Finset.mem_filter.mp hx).2
  have bd : S ⊆ Finset.Icc 0 n := fun x hx => hb (Finset.mem_union_right _ (hX _ hx))
  have pair : ∃ x ∈ S, ∃ y ∈ S, x ≠ y := by
    by_contra! h
    obtain ⟨x,hx⟩ := hsne
    have ex : S = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx,fun y hy => h y hy x hx⟩
    have hb' : P ∪ Q ⊆ Finset.Icc 0 n := Finset.subset_union_left.trans hb
    have dv (d) (hd : d ∈ J) : (p:ℤ) ∣ GK1362.row P Q d x := by
      have hr : (p:ℤ) ∣ ∑ y ∈ S, C d y * z y := hrow d hd
      rw [ex,Finset.sum_singleton] at hr
      exact ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hr).resolve_right (hP _ hx)
    have er := GK1362.single P Q n x p hb' (Finset.mem_Icc.mp (bd hx)).2
      (fun h => Finset.disjoint_left.mp hdis h (hX _ hx)) hp s hn ht dv
    have h0 (d : ℕ) (hd : d ∈ J) : M d x = 0 := by
      have hC0 : C d x = 0 := er d hd
      rw [← hC,hC0,Int.cast_zero]
    have z0 := hfree (fun i => if i=x then 1 else 0) (by
      intro d hd
      apply Finset.sum_eq_zero
      intro y _
      by_cases heq : y = x
      · rw [heq,h0 d hd,zero_mul]
      · simp [heq]) x (hsub hx)
    simp at z0
  exact GK1362.extreme P Q S n p a b z hab (Finset.mem_Icc.mp
    (hb (Finset.mem_union_left _ hB))).2 hI hsne bd pair hP hrow (GK1362.opp P Q a b ha hB hI s hn ht)
