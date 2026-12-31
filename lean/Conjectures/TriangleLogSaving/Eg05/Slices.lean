import Conjectures.TriangleLogSaving.Eg05.Diagonal

open Finset
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace EG05

variable {M W k j : ℕ} {A B : Side} {U V : Box} {x y : Seed}

namespace Oct

variable {R : Type}

abbrev Eight (R : Type) := ((R × R) × R × R) × ((R × R) × R × R)

def pack (x : Oct R) : Eight R := (((x.a,x.b),x.c,x.d),((x.e,x.f),x.g,x.h))
def unpack (x : Eight R) : Oct R :=
  ⟨x.1.1.1,x.1.1.2,x.1.2.1,x.1.2.2,x.2.1.1,x.2.1.2,x.2.2.1,x.2.2.2⟩
lemma pack_inj : Function.Injective (pack (R:=R)) :=
  Function.LeftInverse.injective (g:=unpack) (fun _ => rfl)
lemma unpack_inj : Function.Injective (unpack (R:=R)) :=
  Function.LeftInverse.injective (g:=pack) (fun _ => rfl)

def all (R : Type) [Fintype R] := (univ : Finset (Eight R)).image unpack

lemma mem_all [Fintype R] (x : Oct R) : x ∈ all R := mem_image.mpr ⟨x.pack,mem_univ _,rfl⟩
lemma all_card [Fintype R] : (all R).card = (Fintype.card R)^8 := by
  rw [all,card_image_of_injective _ unpack_inj,card_univ]
  simp only [Eight,Fintype.card_prod]
  ring

lemma ext_eq {x y : Oct R} : x = y ↔
    x.a = y.a ∧ x.b = y.b ∧ x.c = y.c ∧ x.d = y.d ∧
    x.e = y.e ∧ x.f = y.f ∧ x.g = y.g ∧ x.h = y.h := by
  rw [← pack_inj.eq_iff]
  simp only [pack,Prod.mk.injEq]; tauto

def keep [DecidableEq R] (U : Box) (m : ℕ → R) (x : Oct R) : Box :=
  ⟨U.a.filter (fun i => m i = x.a),U.b.filter (fun i => m i = x.b),
   U.c.filter (fun i => m i = x.c),U.d.filter (fun i => m i = x.d),
   U.e.filter (fun i => m i = x.e),U.f.filter (fun i => m i = x.f),
   U.g.filter (fun i => m i = x.g),U.h.filter (fun i => m i = x.h)⟩

lemma mem_keep [DecidableEq R] {z : Oct R} {m : ℕ → R} :
    x ∈ (U.keep m z).points ↔ x ∈ U.points ∧ x.map m = z := by
  rw [mem_points,mem_points,ext_eq]
  simp only [keep,mem_filter,map]; tauto

def cutbox (U : Box) (k : ℕ) (z : Oct (ZMod k)) : Box := U.keep Nat.cast z
def eligible (U : Box) (k : ℕ) := U.points.filter (Divides k)
def slices (U : Box) (k : ℕ) := (U.eligible k).image (fun x => x.map (Nat.cast : ℕ → ZMod k))

lemma slices_card [NeZero k] : (U.slices k).card ≤ k^8 := by
  have h : U.slices k ⊆ all (ZMod k) := fun x _ => mem_all x
  simpa only [all_card,ZMod.card] using card_le_card h

end Oct

def residue (k : ℕ) (x : Seed) : Oct (ZMod k) := x.map Nat.cast

lemma residue_lift (k : ℕ) (x : Seed) :
    residue k x = (lift x).map (Int.castRingHom (ZMod k)) := by
  simp [residue,lift,Oct.map]

lemma divides_iff (k : ℕ) (x : Seed) :
    Divides k x ↔ (residue k x).P = 0 ∧ (residue k x).Q = 0 := by
  rw [Divides,residue_lift,Oct.map_P,Oct.map_Q]
  simp only [Int.coe_castRingHom,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma mem_eligible : x ∈ U.eligible k ↔ x ∈ U.points ∧ Divides k x := mem_filter

lemma slice_div {z : Oct (ZMod k)} (hz : z ∈ U.slices k)
    (hx : x ∈ (U.cutbox k z).points) : Divides k x := by
  obtain ⟨y,hy,hz⟩ := mem_image.mp hz
  have he : residue k x = residue k y := (Oct.mem_keep.mp hx).2.trans hz.symm
  rw [divides_iff,he,← divides_iff]
  exact (mem_eligible.mp hy).2

structure Ready (U : Box) (M W : ℕ) : Prop where
  lhs : Valid (U.lhs U) M W
  rhs : Valid (U.rhs U) M W

lemma Valid.mono (h : Valid A M W)
    (hb : B.B ⊆ A.B) (hd : B.ds ⊆ A.ds) (hg : B.gs ⊆ A.gs) (hf : B.fs ⊆ A.fs) :
    Valid B M W := by
  have hc : B.bs ⊆ A.bs := union_subset_union hb hf
  obtain ⟨z,hz,hh⟩ := h.narrow
  exact ⟨fun p hp => h.d p (hd hp),fun p hp => h.g p (hg hp),fun p hp => h.b p (hc hp),
    fun p hp q hq => h.db p (hd hp) q (hc hq),fun p hp q hq => h.gb p (hg hp) q (hc hq),
    fun p hp q hq => h.dg p (hd hp) q (hg hq),fun p hp q hq => h.bf p (hb hp) q (hf hq),
    z,hz,fun p hp => hh p (hc hp)⟩

lemma Ready.cut_lhs (h : Ready U M W) (z : Oct (ZMod k)) (w : Oct (ZMod j)) :
    Valid ((U.cutbox k z).lhs (U.cutbox j w)) M W := by
  apply h.lhs.mono
  · exact inter_subset_inter (filter_subset _ _) (filter_subset _ _)
  all_goals exact union_subset_union (filter_subset _ _) (filter_subset _ _)

lemma Ready.cut_rhs (h : Ready U M W) (z : Oct (ZMod k)) (w : Oct (ZMod j)) :
    Valid ((U.cutbox k z).rhs (U.cutbox j w)) M W := by
  apply h.rhs.mono
  · exact inter_subset_inter (filter_subset _ _) (filter_subset _ _)
  all_goals exact union_subset_union (filter_subset _ _) (filter_subset _ _)

lemma split_clash {R : Type*} [AddCommMonoid R] (U : Box) (k j : ℕ)
    (f : Seed × Seed → R) :
    ∑ p ∈ clash (U.eligible k) (U.eligible j), f p =
    ∑ z ∈ U.slices k ×ˢ U.slices j,
      ∑ p ∈ clash (U.cutbox k z.1).points (U.cutbox j z.2).points, f p := by
  let F := fun p : Seed × Seed => (residue k p.1,residue j p.2)
  let S := clash (U.eligible k) (U.eligible j)
  have hF (p) (hp : p ∈ S) : F p ∈ U.slices k ×ˢ U.slices j :=
    mem_product.mpr ⟨mem_image_of_mem _ (mem_clash.mp hp).1.1,
      mem_image_of_mem _ (mem_clash.mp hp).1.2⟩
  rw [← sum_fiberwise_of_maps_to hF f]
  apply sum_congr rfl
  intro z hz
  obtain ⟨hu,hv⟩ := mem_product.mp hz
  have he : S.filter (fun p => F p = z) =
      clash (U.cutbox k z.1).points (U.cutbox j z.2).points := by
    ext p
    rw [mem_filter,mem_clash,mem_clash,mem_eligible,mem_eligible]
    constructor
    · rintro ⟨⟨⟨⟨hx,_⟩,⟨hy,_⟩⟩,h⟩,he⟩
      exact ⟨⟨Oct.mem_keep.mpr ⟨hx,congrArg Prod.fst he⟩,
        Oct.mem_keep.mpr ⟨hy,congrArg Prod.snd he⟩⟩,h⟩
    · rintro ⟨⟨hx,hy⟩,h⟩
      obtain ⟨ha,hb⟩ := Oct.mem_keep.mp hx
      obtain ⟨hc,hd⟩ := Oct.mem_keep.mp hy
      exact ⟨⟨⟨⟨ha,slice_div hu hx⟩,⟨hc,slice_div hv hy⟩⟩,h⟩,Prod.ext hb hd⟩
  rw [he]

open Fourier
variable {L : ℕ} [NeZero L]

def defect (U : Box) (k j M W L : ℕ) [NeZero L] :=
  corr (U.eligible k) (U.eligible j) k j (univ : Finset (ZMod L)) -
    corr (U.eligible k) (U.eligible j) k j (front M W L)

theorem Ready.defect_le (h : Ready U M W) (s : Scale M W) (r : Room M L)
    (p : PairSize W j k) (hk : k.Prime) (hj : j.Prime) :
    ‖defect U k j M W L‖ ≤ (∑ x ∈ clash (U.eligible k) (U.eligible j), 4*equalMass k j x) +
      (M:ℝ)^8/W^84 := by
  letI : NeZero k := ⟨hk.ne_zero⟩
  letI : NeZero j := ⟨hj.ne_zero⟩
  let Z := U.slices k ×ˢ U.slices j
  let A := fun z : Oct (ZMod k) × Oct (ZMod j) => U.cutbox k z.1
  let B := fun z : Oct (ZMod k) × Oct (ZMod j) => U.cutbox j z.2
  let C := fun z => clash (A z).points (B z).points
  have hh (z) (hz : z ∈ Z) :
      ‖corr (A z).points (B z).points k j (univ : Finset (ZMod L)) -
        corr (A z).points (B z).points k j (front M W L)‖ ≤
      (∑ x ∈ C z, 4*equalMass k j x)+(M:ℝ)^8/W^100 := by
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    have hl := h.cut_lhs z.1 z.2
    have hr := h.cut_rhs z.1 z.2
    rw [← mul_sum]
    exact (corr_variance s r p hl hr (fun _ => slice_div ha) (fun _ => slice_div hb)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (diagonal_bound s.toSpan p hk hj hl hr)
        (by norm_num)) le_rfl)
  unfold defect corr
  rw [split_clash,split_clash U k j (entry k j (front M W L)),← sum_sub_distrib,
    split_clash U k j (fun x => 4*equalMass k j x)]
  apply (norm_sum_le _ _).trans ((sum_le_sum hh).trans ?_)
  rw [sum_add_distrib]
  refine add_le_add le_rfl ?_
  have hz : (Z.card:ℝ) ≤ (W:ℝ)^16 := by
    have hu : Z.card ≤ W^16 := by
      rw [show Z = U.slices k ×ˢ U.slices j from rfl,card_product]
      exact (Nat.mul_le_mul (Oct.slices_card.trans (Nat.pow_le_pow_left p.bl 8))
        (Oct.slices_card.trans (Nat.pow_le_pow_left p.al 8))).trans_eq (by ring)
    exact_mod_cast hu
  rw [sum_const,nsmul_eq_mul]
  have hw := s.pos
  refine (mul_le_mul_of_nonneg_right hz (by positivity)).trans_eq ?_
  field_simp

end EG05
end
