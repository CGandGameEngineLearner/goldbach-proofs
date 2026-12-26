import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup055

-- Invoice
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Sound

variable {E F : ℕ → Prop} {A C : ℝ}

structure SetOK (J : ℕ) (l : ℤ) (x y u : ℝ) (H : ℕ) (S : Finset ℕ) : Prop where
  range : scope H l S
  good : ∀ n ∈ S, SoundPair J l x y u H n

lemma SetOK.sub (h : SetOK J l x y u H S) (hs : Q ⊆ S) : SetOK J l x y u H Q :=
  ⟨h.range.sub hs,fun n hn => h.good n (hs hn)⟩

structure Invoice (y u : ℝ) (H : ℕ) (W : ℕ → ℝ) (E : ℕ → Prop) (A : ℝ) : Prop where
  nn : ∀ n, 0 ≤ W n
  cover : ∃ U, (∀ n, 0 ≤ U n) ∧ pop (boxes y u H) U ≤ Scale.pw (y+A) H ∧
    ∀ n, 0 < n → Normal y u H n → E n → W n ≤ Scale.pw (3*grain) H * U (part (zone y H) n)

lemma invoice_pair (h : Control J κ l x y u) (hl : l ≠ 0) :
    ∀ᶠ H : ℕ in atTop, ∀ W V E F A C, Invoice y u H W E A → Invoice y u H V F C →
      ∀ S, SetOK J l x y u H S → (∀ n ∈ S, E n) → (∀ n ∈ S, F (move l n)) →
      ∑ n ∈ S, W n * V (move l n) ≤ H * Scale.pw (A+C+7*grain) H := by
  filter_upwards [cell_weight h.ypos h.wider h.thin hl grain_pos] with H hh W V E F A C hw hv S hs he hf
  obtain ⟨U,hu,hp,h1⟩ := hw.cover
  obtain ⟨R,hr,hq,h2⟩ := hv.cover
  have hc := hh _ hs.range (fun n hn => ⟨(hs.good n hn).left.short,
    (hs.good n hn).right.short⟩) U R hu hr
  have hh' := hc.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hp hq (sum_nonneg fun n _ => div_nonneg (hr n) (Nat.cast_nonneg _))
      (pw_pos _ _).le) (mul_nonneg (Nat.cast_nonneg H) (pw_pos _ _).le))
  have h3 := mul_le_mul_of_nonneg_left hh' (sq_nonneg (Scale.pw (3*grain) H))
  refine le_trans ?_ (h3.trans_eq ?_)
  · rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    have hn' := hs.good n hn
    refine (mul_le_mul (h1 _ (hs.range.left hn) hn'.left (he n hn))
      (h2 _ (hs.range.right hn) hn'.right (hf n hn)) (hv.nn _)
      (mul_nonneg (pw_pos _ _).le (hu _))).trans_eq ?_
    rw [mul_mul_mul_comm,← pow_two]
  · rw [mul_assoc (↑H : ℝ),mul_left_comm (Scale.pw (3*grain) H ^ 2),pow_two,
      ← pw_add,← pw_add,← pw_add,← pw_add]
    congr 2
    ring

lemma normal_fee (hH : 0 ≤ ll H) (n : ℕ) (hw : ∀ n, 0 ≤ W n) :
    W n ≤ Scale.pw (3*grain) H * W n :=
  le_mul_of_one_le_left (hw _) ((pw_zero _).ge.trans
    (pw_mono hH (by norm_num [grain])))

lemma Tame.full_invoice (h : Tame J κ Z W) (hy : 0 < y) (hu : 0 < u) :
    ∀ᶠ H : ℕ in atTop, Invoice y u H W (fun _ => True) grain := by
  filter_upwards [h.full_price hy hu grain_pos,(bottom_big hy).eventually_ge_atTop J,grow_ll.nn]
    with H hh hj hl
  refine ⟨h.nn,W,h.nn,hh,fun n hn ht _ => (ht.full h hj hn).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pw_mono hl (by norm_num [grain])) (h.nn _)

lemma Tame.front_invoice (h : Tame J κ Z W) (hy : 0 < y) (hu : 0 < u) :
    ∀ᶠ H : ℕ in atTop, ∀ r, J ≤ r → r ≤ Scale.bottom y H →
      Invoice y u H (front W r) (fun _ => True) grain := by
  filter_upwards [h.front_price hy hu grain_pos,grow_ll.nn] with H hh hl r hr ht
  have hn := (front_mul h.toPosMul r).nn
  refine ⟨hn,front W r,hn,hh r hr ht,fun n _ _ _ => ?_⟩
  rw [zone,front_id W ht]
  exact normal_fee hl n hn
end Twin

end DM
end

-- Penalties
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Sound

lemma Tame.mask_invoice (h : Tame J κ Z W) (hy : highMark < y) (hu : 0 < u) (i : ℕ) :
    ∀ᶠ H : ℕ in atTop, Invoice y u H W (fun n => ¬ASingle.Typical eta H i n) (-(3/100)) := by
  have he := lt_trans (by norm_num [highMark] : 0 < highMark) hy
  filter_upwards [h.mask_price hy hu i,(bottom_big he).eventually_ge_atTop J,grow_ll.nn]
    with H hh hj hl
  refine ⟨h.nn,mask W H i,mask_nn h.toPosMul _ _,hh,fun n hn ht he =>
    (ht.full h hj hn).trans ?_⟩
  exact mul_le_mul (pw_mono hl (by norm_num [grain]))
    (mask_le h.toPosMul (part_dvd (zone_p _ _) n) he) (h.nn _) (pw_pos _ _).le

lemma Tame.mark_invoice (h : Tame J κ Z W) (hy : highMark < y) (hu : 0 < u) :
    ∀ᶠ H : ℕ in atTop, Invoice y u H W (fun n => (Mark.hits (marks H) n).card ≤ 2)
      (-(6/1000)) := by
  have he := lt_trans (by norm_num [highMark] : 0 < highMark) hy
  filter_upwards [h.mark_price hy hu,(bottom_big he).eventually_ge_atTop J,grow_ll.nn,
    (pw_big grain_pos).eventually_ge_atTop 256] with H hh hj hl hc
  refine ⟨h.nn,damp W (marks H),damp_nn h.toPosMul _,hh,fun n hn ht ha =>
    (ht.full h hj hn).trans ?_⟩
  have hs := belt_in hl hy.le lowMark
  have hp : primes (marks H) := fun p hp => (mem_belt.mp hp).2
  have hb := damp_cover (n:=part (zone y H) n) (P:=marks H) h.toPosMul
    (by rwa [hits_nest hp (zone_p _ _) hs hn])
  refine (mul_le_mul_of_nonneg_left hb (pw_pos _ _).le).trans ?_
  rw [← mul_assoc,show 3*grain = 2*grain+grain by ring,pw_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (pw_pos _ _).le)
    (damp_nn h.toPosMul _ _)

lemma Tame.witness_invoice (h : Tame J κ Z W) (hy : highMark < y) (hu : 0 < u) :
    ∀ᶠ H : ℕ in atTop, Invoice y u H W (fun n => clearOf (witness H) n) (-(9/100)) := by
  have he := lt_trans (by norm_num [highMark] : 0 < highMark) hy
  filter_upwards [h.witness_price hy hu,(bottom_big he).eventually_ge_atTop J,grow_ll.nn]
    with H hh hj hl
  refine ⟨h.nn,damp W (witness H),damp_nn h.toPosMul _,hh,fun n hn ht ha =>
    (ht.full h hj hn).trans ?_⟩
  have hf : clearOf (witness H) (part (zone y H) n) :=
    fun p hp hd => ha p hp (dvd_trans hd (part_dvd (zone_p y H) n))
  rw [damp_free _ hf]
  exact mul_le_mul_of_nonneg_right (pw_mono hl (by norm_num [grain])) (h.nn _)
end Twin

end DM
end

-- Ledger
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

variable {i : ℕ} {U : ℕ → ℝ} {A : ℝ}

def Allowed (W : ℕ → ℝ) (J H : ℕ) (U : ℕ → ℝ) :=
  U = W ∨ ∃ r, J ≤ r ∧ r ≤ root H ∧ U = front W r

lemma Allowed.nn (h : Allowed W J H U) (hw : PosMul W) (n : ℕ) : 0 ≤ U n := by
  rcases h with rfl | ⟨r,_,_,rfl⟩
  · exact hw.nn _
  exact hw.nn _

lemma Allowed.bound (h : Allowed W J H U) (hw : Tame J κ Z W) (hn : 0 < n) :
    U n ≤ Z * major J κ n := by
  rcases h with rfl | ⟨r,_,_,rfl⟩
  · exact hw.dvd hn (dvd_refl _)
  exact hw.dvd hn (part_dvd (small_primes r) n)

def spentBy (V : ℕ → ℝ) (H : ℕ) (l : ℤ) (S : Finset ℕ) (W : ℕ → ℝ) (A : ℝ) :=
  ∑ n ∈ S, W n * V (move l n) ≤ H * Scale.pw A H

lemma spentBy.up (h : spentBy V H l S W x) (hh : 0 ≤ ll H) (he : x ≤ y) :
    spentBy V H l S W y :=
  le_trans h (mul_le_mul_of_nonneg_left (pw_mono hh he) (Nat.cast_nonneg _))

structure Ledger (W V : ℕ → ℝ) (J : ℕ) (l : ℤ) (x y u : ℝ) (H i : ℕ) : Prop where
  both : ∀ S, SetOK J l x y u H S → ∀ U, Allowed W J H U → spentBy V H l S U (1/10000)
  tags : ∀ S, SetOK J l x y u H S → (∀ n ∈ S, (Mark.hits (marks H) n).card ≤ 2) →
    spentBy V H l S W (-(59/10000))
  atyp : ∀ S, SetOK J l x y u H S → (∀ n ∈ S, ¬ASingle.Typical eta H i (move l n)) →
    ∀ U, Allowed W J H U → spentBy V H l S U (-(2/100))
  miss : ∀ S, SetOK J l x y u H S → (∀ n ∈ S, clearOf (witness H) (move l n)) →
    ∀ U, Allowed W J H U → spentBy V H l S U (-(2/100))

lemma ledger (hw : Tame J κ Z W) (hv : Tame J κ Z V) (h : Control J κ l x y u)
    (hl : l ≠ 0) (i : ℕ) :
    ∀ᶠ H in atTop, Ledger W V J l x y u H i := by
  filter_upwards [invoice_pair h hl,hw.full_invoice h.ypos h.upos,
    hv.full_invoice h.ypos h.upos,hw.front_invoice h.ypos h.upos,
    hw.mark_invoice h.gap h.upos,hv.mask_invoice h.gap h.upos i,
    hv.witness_invoice h.gap h.upos,grow_ll.nn] with H hh hf hg ht hr hm hs he
  have hu : ∀ U, Allowed W J H U → Invoice y u H U (fun _ => True) grain := by
    rintro U (rfl | ⟨r,h1,h2,rfl⟩)
    · exact hf
    exact ht r h1 (h2.trans (bot_mono he ((by norm_num [zeroCut,highMark] :
      zeroCut ≤ highMark).trans h.gap.le)))
  constructor
  · intro S ho U ha
    exact spentBy.up (hh _ _ _ _ _ _ (hu U ha) hg S ho (by simp) (by simp)) he
      (by norm_num [grain])
  · intro S ho hp
    exact spentBy.up (hh _ _ _ _ _ _ hr hg S ho hp (by simp)) he (by norm_num [grain])
  · intro S ho hp U ha
    exact spentBy.up (hh _ _ _ _ _ _ (hu U ha) hm S ho (by simp) hp) he (by norm_num [grain])
  · intro S ho hp U ha
    exact spentBy.up (hh _ _ _ _ _ _ (hu U ha) hs S ho (by simp) hp) he (by norm_num [grain])
end Twin

end DM
end

-- Pieces
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Mark (hits con twice fee paid cap)
open OGP.Gain (Column convSum)

variable {i k j : ℕ} {g f β : ℕ → ℂ} {A D c : ℝ}

lemma part_off (hp : primes P) (hn : 0 < n) (hc : clearOf P n) : part P n = 1 := by
  simpa using part_mul hp Nat.one_pos hn (by simp [smoothOn]) hc

lemma part_quot (hp : primes P) (hn : 0 < n) (hd : m ∣ n) (hc : clearOf P m) :
    part P (n/m) = part P n := by
  have hm := Nat.pos_of_dvd_of_pos hd hn
  have he := part_product P hm (Mark.pos_div hn hd)
  rw [Nat.mul_div_cancel' hd,part_off hp hm hc,one_mul] at he
  exact he.symm

lemma rest_factor (hn : 0 < n) (hd : m ∣ n) (hc : clearOf (zone y H) m) :
    rest y H n = m * rest y H (n/m) := by
  have he := part_quot (zone_p y H) hn hd hc
  have hu := part_dvd (zone_p y H) (n/m)
  rw [rest,rest,← he,← Nat.mul_div_assoc _ hu,Nat.mul_div_cancel' hd]

lemma rest_pos (hn : 0 < n) (y : ℝ) (H : ℕ) : 0 < rest y H n :=
  Mark.pos_div hn (part_dvd (zone_p _ _) n)

lemma rest_dvd (y : ℝ) (H n : ℕ) : rest y H n ∣ n :=
  Nat.div_dvd_of_dvd (part_dvd (zone_p _ _) n)

lemma rest_clear (hn : 0 < n) (hd : m ∣ rest y H n) : clearOf (zone y H) m :=
  fun p hp h => part_clear (zone_p y H) hn p hp (dvd_trans h hd)

lemma rest_quot (hn : 0 < n) (hd : m ∣ rest y H n) :
    rest y H (n/m) = rest y H n / m := by
  have hm := Nat.pos_of_dvd_of_pos hd (rest_pos hn _ _)
  have he := rest_factor hn (dvd_trans hd (rest_dvd _ _ _)) (rest_clear hn hd)
  rw [he,Nat.mul_div_cancel_left _ hm]

abbrev piece (H n : ℕ) := part (zone zeroCut H) n
abbrev crumb (H n : ℕ) := rest zeroCut H n

lemma portions (H n : ℕ) : piece H n * crumb H n = n :=
  Nat.mul_div_cancel' (part_dvd (zone_p _ _) _)

lemma crumb_rough (hn : 0 < n) (hd : m ∣ crumb H n) : Rough (root H) m :=
  (small_rough _ (Nat.pos_of_dvd_of_pos hd (rest_pos hn _ _))).mp (rest_clear hn hd)

lemma crumb_coprime (hn : 0 < n) (H : ℕ) : (piece H n).Coprime (crumb H n) :=
  (clear_cop (part_pos (zone_p zeroCut H) n) (part_clear (zone_p _ _) hn)
    (part_smooth (zone_p _ _) _)).symm

lemma marks_prime (H : ℕ) : primes (marks H) := fun _ h => (mem_belt.mp h).2

lemma marks_size (hh : 0 ≤ ll H) (hp : p ∈ marks H) : root H < p :=
  (bot_mono hh order5).trans_lt (mem_belt.mp hp).1.1

lemma hit_crumb (hh : 0 ≤ ll H) (n : ℕ) :
    hits (marks H) (crumb H n) = hits (marks H) n := by
  ext p
  rw [hits,hits,mem_filter,mem_filter,and_congr_right_iff]
  intro hp
  refine ⟨fun hd => dvd_trans hd (rest_dvd _ _ _),fun hd => ?_⟩
  have ht := marks_prime _ p hp
  rw [← portions H n] at hd
  refine (ht.dvd_mul.mp hd).resolve_left (fun h => ?_)
  have he := part_smooth (zone_p zeroCut H) n
    (ht.mem_primeFactors h (part_pos (zone_p zeroCut H) n).ne')
  exact (marks_size hh hp).not_ge (mem_small.mp he).2
end Twin

end DM
end

-- Parcel
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Mark (hits con twice fee paid cap)
open OGP.Gain (Column convSum)

variable {i k j : ℕ} {g f β : ℕ → ℂ} {A D c : ℝ}

def parcel (H : ℕ) (W K : ℕ → ℝ) (n : ℕ) : ℂ :=
  if crumb H n ∈ marks H then (K (piece H n):ℂ) * (W (crumb H n):ℂ) else 0

def roughSupport (H : ℕ) (g : ℕ → ℂ) := ∀ m, g m ≠ 0 → Rough (root H) m

lemma piece_dvd (hn : 0 < n) (hd : m ∣ n) (hr : Rough (root H) m) :
    piece H (n/m) = piece H n :=
  part_quot (zone_p _ _) hn hd ((small_rough _ (Nat.pos_of_dvd_of_pos hd hn)).mpr hr)

lemma crumb_split (hn : 0 < n) (hd : m ∣ n) (hr : Rough (root H) m) :
    crumb H n = m * crumb H (n/m) :=
  rest_factor hn hd ((small_rough _ (Nat.pos_of_dvd_of_pos hd hn)).mpr hr)

lemma parcel_sum (hg : roughSupport H g) (hn : 0 < n) (W K : ℕ → ℝ) :
    convSum g (parcel H W K) n = (K (piece H n):ℂ) * Mark.add (marks H) W g (crumb H n) := by
  let D := n.divisors.filter fun m => Rough (root H) m ∧ crumb H (n/m) ∈ marks H
  have hp (m : ℕ) (hm : m ∈ D) : m ∣ n ∧ Rough (root H) m ∧ crumb H (n/m) ∈ marks H :=
    ⟨(Nat.mem_divisors.mp (mem_filter.mp hm).1).1,(mem_filter.mp hm).2⟩
  have hf (m : ℕ) (hm : m ∈ D) : crumb H n / crumb H (n/m) = m := by
    obtain ⟨hd,hr,_⟩ := hp m hm
    rw [crumb_split hn hd hr,Nat.mul_div_cancel _ (rest_pos (Mark.pos_div hn hd) _ _)]
  have hi (p : ℕ) (hh : p ∈ hits (marks H) (crumb H n)) :
      crumb H (n / (crumb H n / p)) = p := by
    have hd := (mem_filter.mp hh).2
    exact (rest_quot hn (Nat.div_dvd_of_dvd hd)).trans (Nat.div_div_self hd (rest_pos hn _ _).ne')
  rw [convSum,Mark.add,mul_sum]
  refine (sum_subset (show D ⊆ n.divisors from filter_subset _ _) ?_).symm.trans ?_
  · intro m hm hh
    by_cases he : g m = 0
    · rw [he,zero_mul]
    have hr := hg m he
    have hh' : crumb H (n/m) ∉ marks H := fun h => hh (mem_filter.mpr ⟨hm,hr,h⟩)
    rw [parcel,ite_eq_right hh',mul_zero]
  refine sum_nbij' (fun m => crumb H (n/m)) (fun p => crumb H n/p) ?_ ?_ hf hi ?_
  · intro m hm
    obtain ⟨hd,hr,ht⟩ := hp m hm
    exact mem_filter.mpr ⟨ht,by rw [crumb_split hn hd hr];exact dvd_mul_left _ _⟩
  · intro p hh
    have he := Nat.div_dvd_of_dvd (mem_filter.mp hh).2
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans he (rest_dvd _ _ _),hn.ne'⟩,
      crumb_rough hn he,by rw [hi p hh];exact (mem_filter.mp hh).1⟩
  · intro m hm
    obtain ⟨hd,hr,ht⟩ := hp m hm
    rw [parcel,ite_eq_left ht,piece_dvd hn hd hr,hf m hm]
    ring
end Twin

end DM
end

-- ParcelBounds
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Mark (hits con twice fee paid cap)
open OGP.Gain (Column convSum)

variable {i k j : ℕ} {g f β : ℕ → ℂ} {A D c : ℝ}

def trim (W : ℕ → ℝ) (d : ℝ) (H n : ℕ) :=
  if n ≤ Scale.bottom (65/100) H ∧ W n ≤ Scale.pw d H then W n else 0

lemma trim_le (hw : PosMul W) (d : ℝ) (H n : ℕ) :
    0 ≤ trim W d H n ∧ trim W d H n ≤ W n ∧ trim W d H n ≤ Scale.pw d H := by
  unfold trim
  split
  next he => exact ⟨hw.nn _,le_rfl,he.2⟩
  exact ⟨le_rfl,hw.nn _,(pw_pos _ _).le⟩

def partner (W : ℕ → ℝ) (d : ℝ) (H : ℕ) := parcel H W (trim W d H)

lemma mark_large :
    ∀ᶠ H : ℕ in atTop, ∀ p ∈ marks H, Real.log H * (2*OGP.Gain.Long.floorSize H) ≤ p := by
  have h0 : 0 < lowMark := origin.trans_le order5
  have ht := top_ratio (by norm_num [lowMark] : 98/100 < lowMark) h0 1
  have he := ((grow_log.right (by norm_num : (0:ℝ) ≤ 2)).vanish_mul ht (-1)).le
    (by norm_num : (-1:ℝ) < 0)
  filter_upwards [he] with H hh p hp
  rw [pw_zero,pow_one,← mul_div_assoc,div_le_iff₀ (top_pos _ _),one_mul,mul_assoc] at hh
  exact hh.trans (Nat.lt_of_floor_lt (mem_belt.mp hp).1.1).le

lemma partner_support (W : ℕ → ℝ) (D : ℝ) :
    ∀ᶠ H : ℕ in atTop, OGP.Gain.Long.supported H (partner W D H) := by
  filter_upwards [mark_large] with H hh n hn
  have hp : crumb H n ∈ marks H := by
    by_contra hu
    simp [partner,parcel,hu] at hn
  exact (hh _ hp).trans (Nat.cast_le.mpr (Nat.div_le_self _ _))

lemma Tame.prime (h : Tame J κ Z W) (hp : p.Prime) (he : J < p) : W p ≤ 4 := by
  simpa using (square_geom (h.out _ he hp)) 1

lemma Tame.mark (h : Tame J κ Z W) (hj : J ≤ root H) (hh : 0 ≤ ll H)
    (he : p ∈ marks H) : W p ≤ 4 :=
  h.prime (marks_prime H _ he) (hj.trans_lt (marks_size hh he))

lemma Tame.partner (h : Tame J κ Z W) (hj : J ≤ root H) (hh : 0 ≤ ll H)
    (D : ℝ) (n : ℕ) : ‖Twin.partner W D H n‖ ≤ Scale.pw D H * 4 := by
  rw [Twin.partner,parcel]
  split
  next he =>
    have ht := trim_le h.toPosMul D H (piece H n)
    rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg ht.1,abs_of_nonneg (h.nn _)]
    exact mul_le_mul ht.2.2 (h.mark hj hh he) (h.nn _) (pw_pos _ _).le
  rw [norm_zero]
  exact mul_nonneg (pw_pos _ _).le (by norm_num)

lemma norm_add_marks (hw : PosMul W) (h4 : ∀ p ∈ P, W p ≤ 4) 
    (hg : ∀ m, m ∣ n → ‖g m‖ ≤ A) :
    ‖Mark.add P W g n‖ ≤ ((hits P n).card:ℝ) * (4*A) := by
  rw [Mark.add,← nsmul_eq_mul,← sum_const]
  refine norm_sum_le_of_le _ fun p hp => ?_
  obtain ⟨he,hd⟩ := mem_filter.mp hp
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw.nn _)]
  exact mul_le_mul (h4 p he) (hg _ (Nat.div_dvd_of_dvd hd)) (norm_nonneg _) (by norm_num)
end Twin

end DM
end

-- Provision
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Mark (hits con twice fee paid cap)
open OGP.Gain (Column convSum)

variable {i k j : ℕ} {g f β : ℕ → ℂ} {A D c : ℝ}

lemma Tame.supply (h : Tame J κ Z W) (D : ℝ) :
    ∀ᶠ H : ℕ in atTop, Supply (D+2) H (Twin.partner W D H) := by
  have h1 := ((pw_grow D).right (by norm_num : (0:ℝ) ≤ 4)).le (show D < D+2 by linarith)
  have h2 := ((pw_grow D).mul ((grow_log.left (by norm_num : (0:ℝ) ≤ 2)).right
    (by norm_num : (0:ℝ) ≤ 4*1))).le (show D+1 < D+2 by linarith)
  filter_upwards [h1,h2,partner_support W D,(bottom_big origin).eventually_ge_atTop J,
    grow_ll.nn] with H hu hv he hj hh
  refine ⟨he,fun n _ => (h.partner hj hh D n).trans hu,fun B hb n hn => ?_⟩
  have hn' := (mem_Ioc.mp hn).1
  have hm := norm_add_marks (g:=B.value) (n:=crumb H n)
    h.toPosMul (fun _ => h.mark (H:=H) hj hh) (fun _ _ => B.bound _)
  rw [Twin.partner,parcel_sum hb hn',norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (trim_le h.toPosMul D H _).1]
  refine (mul_le_mul (trim_le h.toPosMul D H _).2.2 hm
    (norm_nonneg _) (pw_pos _ _).le).trans (le_trans ?_ hv)
  rw [hit_crumb hh]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by norm_num)) (pw_pos _ _).le
  exact (Mark.card hn' (marks_prime H)).trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (Nat.cast_le.mpr (mem_Ioc.mp hn).2)) (by norm_num))

lemma Tame.mark_growth (h : Tame J κ Z W) :
    ∀ᶠ H : ℕ in atTop, ∀ p ∈ marks H, W p ≤ 4 := by
  filter_upwards [(bottom_big origin).eventually_ge_atTop J,grow_ll.nn] with H hj hh
  exact fun p hp => h.mark hj hh hp

lemma partner_sum (hg : roughSupport H g) (hn : 0 < n) (W : ℕ → ℝ) (D : ℝ) :
    convSum g (partner W D H) n = (trim W D H (piece H n):ℂ) *
      Mark.add (marks H) W g (crumb H n) :=
  parcel_sum hg hn _ _
end Twin

end DM
end

-- ThreeTags
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter 
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Twin
open Sift Scale

variable {H X n m p q r t a b d e J : ℕ} {P Q S : Finset ℕ} {l : ℤ}
  {Y T B Z δ κ σ x y u v : ℝ} {W V : ℕ → ℝ}

open Mark (hits con twice fee paid cap)
open OGP.Gain (Column convSum)

variable {i k j : ℕ} {g f β : ℕ → ℂ} {A D c : ℝ}

def rate3 : ℕ → ℕ → ℝ
  | 0, v => 1 / (((v:ℝ)+1)*(v+2)*(v+3))
  | k+1, v => (v:ℝ)*rate3 k (v-1)

lemma rate_eq (n : ℕ) : rate3 3 n = if 3 ≤ n then 1 else 0 := by
  rcases n with _|(_|(_|n))
  all_goals simp [rate3]
  field_simp
  ring

lemma peeling (hp : primes P) (hn : Squarefree n) (h : p ∈ hits P n) :
    p.Coprime (n/p) ∧ (hits P (n/p)).card = (hits P n).card-1 := by
  obtain ⟨he,hd⟩ := mem_filter.mp h
  have ht := Nat.mul_div_cancel' hd
  have hs := Nat.coprime_of_squarefree_mul (ht.symm ▸ hn : Squarefree (p*(n/p)))
  refine ⟨hs,?_⟩
  have hh := hits_sum hp hs
  rw [ht,hits_p hp (hp _ he),ite_eq_left he,card_singleton] at hh
  omega

def pays (P : Finset ℕ) (W U : ℕ → ℝ) (n j : ℕ) :=
  ∀ d, d ∣ n → U d = W d * rate3 j (hits P d).card

lemma pays.next (hw : PosMul W) (hp : primes P) (hn : Squarefree n)
    (h : pays P W V n j) : pays P W (con P W V) n (j+1) := by
  intro d hd
  have hs := hn.squarefree_of_dvd hd
  have h0 := Nat.pos_of_ne_zero hs.ne_zero
  rw [con,rate3,show W d * ((hits P d).card * rate3 j ((hits P d).card-1)) =
    (hits P d).card * (W d * rate3 j ((hits P d).card-1)) by ring,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun p he => ?_
  obtain ⟨hc,hh⟩ := peeling hp hs he
  obtain ⟨ht,hu⟩ := mem_filter.mp he
  rw [h _ (dvd_trans (Nat.div_dvd_of_dvd hu) hd),hh,← mul_assoc,← hw.mul p _
    (hp _ ht).pos (Mark.pos_div h0 hu) hc,Nat.mul_div_cancel' hu]

lemma pay_three (hw : PosMul W) (hp : primes P) (hn : Squarefree n)
    (hc : ∀ d, d ∣ n → W d ≤ A) :
    con P W (twice P W (cap A W (paid P W))) n = if 3 ≤ (hits P n).card then W n else 0 := by
  have he : pays P W (cap A W (paid P W)) n 0 := by
    intro d hd
    rw [cap,ite_eq_left (hc _ hd)]
    rfl
  have h1 := he.next hw hp hn
  have h2 := h1.next hw hp hn
  have h3 := h2.next hw hp hn
  have hh := h3 n (dvd_refl _)
  rw [rate_eq] at hh
  simpa [twice,mul_ite] using hh
end Twin

end DM
end
