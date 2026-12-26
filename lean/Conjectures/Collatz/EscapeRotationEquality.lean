import Mathlib
import Conjectures.Collatz.EscapeParityCode

namespace EscapeEqualityCore
open Finset

def T (x : ℕ) := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
def W (x n : ℕ) := ((range n).filter (fun i => T^[i] x % 2 = 1)).card

lemma count_succ (x j : ℕ) : W x (j+1) = W x j + T^[j] x % 2 := by
  have h : j ∉ (range j).filter (fun i => T^[i] x % 2 = 1) := by simp
  unfold W
  rw [range_add_one, filter_insert]
  rcases Nat.mod_two_eq_zero_or_one (T^[j] x) with h0 | h1
  · simp [h0]
  · simp [h1, h]

lemma step (u : ℕ) : 3^(u % 2)*u ≤ 2*T u := by
  rcases Nat.mod_two_eq_zero_or_one u with h | h <;> simp [T,h] <;> omega

lemma step_back (u M j : ℕ) (hm : M ≤ 2*T u) :
    (M-(j+1))*(2*T u) ≤ (M-j)*(3^(u % 2)*u) := by
  rcases Nat.mod_two_eq_zero_or_one u with h | h
  · have ht : 2*T u = u := by simp [T,h]; omega
    rw [ht,h,pow_zero,one_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · have ht : 2*T u = 3*u+1 := by simp [T,h]; omega
    rw [ht,h,pow_one]
    by_cases hj : j < M
    · rw [show M-j = M-(j+1)+1 by omega]
      nlinarith only [show M-(j+1) ≤ 3*u by omega]
    · simp [show M-(j+1) = 0 by omega]

lemma lower (x j : ℕ) : 3^(W x j)*x ≤ 2^j*T^[j] x := by
  induction j with
  | zero => simp [W]
  | succ j ih =>
    rw [count_succ,pow_add (3:ℕ),pow_succ (2:ℕ),Function.iterate_succ_apply']
    nlinarith only [Nat.mul_le_mul_left (3^(T^[j] x % 2)) ih,
      Nat.mul_le_mul_left (2^j) (step (T^[j] x))]

lemma upper (x j M : ℕ) (hm : ∀ i, 0 < i → i ≤ j → M ≤ 2*T^[i] x) :
    (M-j)*2^j*T^[j] x ≤ M*3^(W x j)*x := by
  induction j with
  | zero => simp [W]
  | succ j ih =>
    have hs := hm (j+1) (by omega) le_rfl
    rw [Function.iterate_succ_apply'] at hs
    rw [count_succ,pow_add (3:ℕ),pow_succ (2:ℕ),Function.iterate_succ_apply']
    have hi := ih (fun i hp hi => hm i hp (by omega))
    nlinarith only [Nat.mul_le_mul_left (3^(T^[j] x % 2)) hi,
      Nat.mul_le_mul_left (2^j) (step_back _ M j hs)]

lemma sep {j : ℕ} (hj : 0 < j) (k : ℕ) : 2^j ≠ (3:ℕ)^k := by
  intro e
  have h : 2 ∣ (3:ℕ)^k := e ▸ dvd_pow_self (2:ℕ) hj.ne'
  exact Nat.not_even_iff_odd.mpr ((show Odd (3:ℕ) by decide).pow) (even_iff_two_dvd.mpr h)

lemma compare {x j M q : ℕ} (hx : 0 < x) (hb : j*2^j < M)
    (hm : ∀ i, 0 < i → i ≤ j → M ≤ 2*T^[i] x) (h : x ≤ q*T^[j] x) :
    2^j ≤ q*3^(W x j) := by
  by_contra! hq
  have hj : j ≤ M := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^j)).trans hb.le
  have he : (M-j)*2^j+j*2^j = M*2^j := by rw [← add_mul,Nat.sub_add_cancel hj]
  have hp := Nat.mul_le_mul_left M (show q*3^(W x j)+1 ≤ 2^j from hq)
  rw [mul_add,mul_one] at hp
  have hg : M*(q*3^(W x j)) < (M-j)*2^j := by omega
  nlinarith only [Nat.mul_le_mul_left ((M-j)*2^j) h, Nat.mul_le_mul_left q (upper _ _ _ hm),
    Nat.mul_lt_mul_of_pos_right hg hx]

lemma rise {x j M : ℕ} (hx : 0 < x) (hj : 0 < j) (hb : j*2^j < M)
    (hm : ∀ i, 0 < i → i ≤ j → M ≤ 2*T^[i] x) (h : x ≤ T^[j] x) :
    2^j < 3^(W x j) := by
  have hq := compare (q := 1) hx hb hm (by simpa using h)
  rw [one_mul] at hq
  exact hq.lt_of_ne (sep hj _)

lemma fall {x j : ℕ} (hx : 0 < x) (hj : 0 < j) (h : T^[j] x ≤ x) :
    3^(W x j) < 2^j := by
  have he := (lower x j).trans (Nat.mul_le_mul_left _ h)
  exact (Nat.le_of_mul_le_mul_right he hx).lt_of_ne (sep hj _).symm

lemma distinct {x n M : ℕ} (hb : n*2^n < M) (hm : ∀ i, i ≤ n → M ≤ 2*T^[i] x) :
    ∀ i j, i < j → j ≤ n → T^[i] x ≠ T^[j] x := by
  intro i j hij hj e
  have hi := hm i (by omega)
  have hp : 0 < T^[i] x := by omega
  have hh : T^[j-i] (T^[i] x) = T^[i] x := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, ←e]
  have hm' : ∀ k, 0 < k → k ≤ j-i → M ≤ 2*T^[k] (T^[i] x) := by
    intro k _ hk
    rw [← Function.iterate_add_apply]
    exact hm _ (by omega)
  have hb' : (j-i)*2^(j-i) < M :=
    lt_of_le_of_lt (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))) hb
  exact (rise hp (by omega) hb' hm' hh.ge).not_ge (fall hp (by omega) hh.le).le

end EscapeEqualityCore

open EscapeEqualityCore


theorem EscapeEqualityCore.floor_code : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let S : ℕ → ℕ → Prop := fun x n => ∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x; let W : ℕ → ℕ → ℕ := fun x n => ((Finset.range n).filter (fun i => T^[i] x % 2 = 1)).card; let G : ℕ → ℕ → Prop := fun x n => S x n ∧ (∀ i : ℕ, i ≤ n → x ≤ T^[i] x) ∧ T^[n] x ≤ 4 * x; ∀ n x : ℕ, 0 < n → 2 * n * 2 ^ n ≤ x → (G x n ↔ ((∀ j : ℕ, 0 < j → j ≤ n → 2 ^ j < 3 ^ W x j) ∧ 3 ^ W x n < 4 * 2 ^ n)))) := by
  intro t0 s0 w0 g0 n x hn hx
  change ((s0 x n ∧ (∀ i : ℕ, i ≤ n → x ≤ T^[i] x) ∧ T^[n] x ≤ 4*x) ↔
    ((∀ j : ℕ, 0 < j → j ≤ n → 2^j < 3^W x j) ∧ 3^W x n < 4*2^n))
  let M := 4*(n*2^n)
  have hpos : 0 < n*2^n := by positivity
  have hM : n*2^n < M := by unfold M; omega
  have hx' : M ≤ 2*x := by unfold M; nlinarith
  have hxp : 0 < x := by omega
  have hb (j : ℕ) (hj : j ≤ n) : j*2^j < M :=
    lt_of_le_of_lt (Nat.mul_le_mul hj (Nat.pow_le_pow_right (by decide) hj)) hM
  constructor
  · rintro ⟨_, hm, hu⟩
    constructor
    · intro j hj h
      exact rise hxp hj (hb j h) (fun i _ h' => hx'.trans (Nat.mul_le_mul_left _ (hm i (h'.trans h)))) (hm j h)
    · have he := (lower x n).trans (Nat.mul_le_mul_left _ hu)
      rw [← mul_assoc, mul_comm (2^n) 4] at he
      apply (Nat.le_of_mul_le_mul_right he hxp).lt_of_ne
      intro e
      have heven : Even ((3:ℕ)^W x n) := e.symm ▸ (show Even (4:ℕ) by decide).mul_right (2^n)
      exact Nat.not_even_iff_odd.mpr ((show Odd (3:ℕ) by decide).pow) heven
  · rintro ⟨hp, hu⟩
    have hm (i : ℕ) (hi : i ≤ n) : x ≤ T^[i] x := by
      by_cases h : i = 0
      · simp [h]
      have he := (Nat.mul_le_mul_right x (hp i (by omega) hi).le).trans (lower x i)
      exact Nat.le_of_mul_le_mul_left he (by positivity)
    have hw (i : ℕ) (hi : i ≤ n) : M ≤ 2*T^[i] x := hx'.trans (Nat.mul_le_mul_left _ (hm _ hi))
    refine ⟨distinct hM hw, hm, ?_⟩
    have hn' : n < M := (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^n)).trans_lt hM
    have hv := upper x n M (fun i _ hi => hw i hi)
    have hq : M*3^(W x n) ≤ (M-n)*2^n*4 := by
      have hd : (M-n)*2^n+n*2^n = M*2^n := by rw [← add_mul,Nat.sub_add_cancel hn'.le]
      have h := Nat.mul_le_mul_left M (show 3^(W x n)+1 ≤ 4*2^n from hu)
      have he : M = 4*(n*2^n) := rfl
      nlinarith only [hd,h,he]
    have he := hv.trans (Nat.mul_le_mul_right _ hq)
    rw [mul_assoc ((M-n)*2^n) 4 x] at he
    exact Nat.le_of_mul_le_mul_left he (Nat.mul_pos (Nat.sub_pos_of_lt hn') (by positivity))

namespace EscapeEqualityCore
open Finset

def pref (s : Finset ℕ) (j : ℕ) := ∑ i ∈ range j, if i ∈ s then 1 else 0

lemma pref_card (s : Finset ℕ) (j : ℕ) : pref s j = ((range j) ∩ s).card := by
  simp [pref]

lemma pref_total {n : ℕ} {s : Finset ℕ} (hs : s ⊆ range n) : pref s n = s.card := by
  rw [pref_card, inter_eq_right.mpr hs]

def rot (n a : ℕ) (s : Finset ℕ) :=
  (range n).filter fun i => (a+i) % n ∈ s

lemma rot_zero {n : ℕ} {s : Finset ℕ} (hs : s ⊆ range n) : rot n 0 s = s := by
  ext i
  by_cases hi : i < n
  · simp [rot, hi, Nat.mod_eq_of_lt hi]
  · have hn : i ∉ s := fun h => hi (mem_range.mp (hs h))
    simp [rot, hi, hn]

lemma rot_comp {n : ℕ} (hn : 0 < n) (a b : ℕ) (s : Finset ℕ) :
    rot n b (rot n a s) = rot n ((a+b) % n) s := by
  ext i
  simp only [rot, mem_filter, mem_range, Nat.mod_lt _ hn, true_and,
    Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

def loopCount (n : ℕ) (s : Finset ℕ) (j : ℕ) :=
  ∑ i ∈ range j, if i % n ∈ s then 1 else 0

lemma loop_small {n j : ℕ} (hj : j ≤ n) (s : Finset ℕ) :
    loopCount n s j = pref s j := by
  apply sum_congr rfl
  intro i hi
  rw [Nat.mod_eq_of_lt ((mem_range.mp hi).trans_le hj)]

lemma loop_step {n j : ℕ} (hj : j ≤ n) (s : Finset ℕ) :
    loopCount n s (n+j) = pref s n + pref s j := by
  rw [←loop_small (le_refl n) s, ←loop_small hj s]
  simp only [loopCount, sum_range_add, Nat.add_mod_left]

lemma rot_sum {n a j : ℕ} (ha : a < n) (hj : j ≤ n) (s : Finset ℕ) :
    pref s a + pref (rot n a s) j = loopCount n s (a+j) := by
  rw [←loop_small ha.le s]
  unfold loopCount
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i hi
  simp [rot, (mem_range.mp hi).trans_le hj]

lemma rot_card {n a : ℕ} (ha : a < n) {s : Finset ℕ} (hs : s ⊆ range n) :
    (rot n a s).card = s.card := by
  have h := rot_sum ha (le_refl n) s
  rw [Nat.add_comm a n, loop_step ha.le, pref_total hs, pref_total (show rot n a s ⊆ range n from filter_subset _ _)] at h
  omega

def Good (n : ℕ) (s : Finset ℕ) := ∀ j : ℕ, 0 < j → j ≤ n → 2^j < 3^(pref s j)

def score (n : ℕ) (s : Finset ℕ) (a : ℕ) := 3^(pref s a) * 2^(n-a)

lemma good_rotation {n : ℕ} (hn : 0 < n) {s : Finset ℕ} (hs : 2^n < 3^(pref s n)) :
    ∃ a < n, Good n (rot n a s) := by
  obtain ⟨a,ha,hmin⟩ := exists_min_image (range n) (score n s) ⟨0,mem_range.mpr hn⟩
  have hlt := mem_range.mp ha
  have hpos : 0 < score n s a := by unfold score; positivity
  refine ⟨a,hlt,?_⟩
  intro j hj h
  have hr := rot_sum hlt h s
  by_cases hc : a+j < n
  · rw [loop_small hc.le] at hr
    have he : score n s a * 3^(pref (rot n a s) j) = score n s (a+j) * 2^j := by
      unfold score
      rw [← hr, pow_add, show n-a = n-(a+j)+j by omega, pow_add (2:ℕ)]
      ring
    have hb := Nat.mul_le_mul_right (2^j) (hmin (a+j) (mem_range.mpr hc))
    rw [←he] at hb
    exact (Nat.le_of_mul_le_mul_left hb hpos).lt_of_ne (sep hj _)
  · let r := a+j-n
    have hrn : r < n := by unfold r; omega
    rw [show a+j = n+r by unfold r; omega, loop_step hrn.le] at hr
    have he : (score n s a * 2^n) * 3^(pref (rot n a s) j) =
        (score n s r * 3^(pref s n)) * 2^j := by
      calc
        _ = 3^(pref s a + pref (rot n a s) j) * 2^(n-a+n) := by unfold score; rw [pow_add,pow_add]; ring
        _ = 3^(pref s n + pref s r) * 2^(n-r+j) := by rw [hr,show n-a+n=n-r+j by unfold r;omega]
        _ = _ := by unfold score; rw [pow_add,pow_add];ring
    have hsmall : score n s a * 2^n < score n s r * 3^(pref s n) :=
      (Nat.mul_lt_mul_of_pos_left hs hpos).trans_le
        (Nat.mul_le_mul_right _ (hmin r (mem_range.mpr hrn)))
    have hstrict := Nat.mul_lt_mul_of_pos_right hsmall (by positivity : 0 < 2^j)
    rw [←he] at hstrict
    exact Nat.lt_of_mul_lt_mul_left hstrict

end EscapeEqualityCore

namespace EscapeEqualityCore
open Finset
open scoped Classical

def G (x n : ℕ) :=
  (∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x) ∧
    (∀ i : ℕ, i ≤ n → x ≤ T^[i] x) ∧ T^[n] x ≤ 4 * x

def code (n x : ℕ) := (range n).filter (fun i => T^[i] x % 2 = 1)

lemma code_inj (n b : ℕ) : Set.InjOn (code n) (↑(Ico b (b+2^n)) : Set ℕ) := by
  have h := Conjectures.Collatz.EscapeParityCode n b
  have he (i x : ℕ) :
      Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i = T^[i] x := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',←ih]
  intro x hx y hy hh
  apply h (mem_Ico.mp hx) (mem_Ico.mp hy)
  change ((range n).filter fun i => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) i % 2 = 1) =
    ((range n).filter fun i => Nat.rec (motive := fun _ => ℕ) y (fun _ y => T y) i % 2 = 1)
  simpa only [he, code] using hh

lemma code_all (n b : ℕ) : (Ico b (b+2^n)).image (code n) = (range n).powerset := by
  apply eq_of_subset_of_card_le
  · intro s hs
    obtain ⟨x,_,rfl⟩ := mem_image.mp hs
    exact mem_powerset.mpr (filter_subset _ _)
  · rw [card_image_of_injOn (code_inj n b), card_powerset, card_range, Nat.card_Ico]
    omega

lemma code_pref {n j : ℕ} (hj : j ≤ n) (x : ℕ) : pref (code n x) j = W x j := by
  rw [pref_card,W]
  congr 1
  ext i
  simp [code]
  omega

noncomputable def goods (n k : ℕ) := ((range n).powersetCard k).filter (Good n)
noncomputable def samples (n k b : ℕ) :=
  (Ico b (b+2^n)).filter (fun x => G x n ∧ W x n = k)

lemma counts {n k b : ℕ} (hn : 0 < n) (hu : 3^k < 4*2^n) (hb : 2*n*2^n ≤ b) :
    (samples n k b).card = (goods n k).card := by
  have h (x : ℕ) (hx : x ∈ Ico b (b+2^n)) :
      G x n ∧ W x n = k ↔ code n x ∈ goods n k := by
    have hcode : G x n ↔ (∀ j, 0 < j → j ≤ n → 2^j < 3^W x j) ∧ 3^W x n < 4*2^n :=
      floor_code n x hn (hb.trans (mem_Ico.mp hx).1)
    rw [hcode, goods, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hp,_⟩,he⟩
      refine ⟨⟨filter_subset _ _,he⟩,?_⟩
      intro j hj h
      rw [code_pref h]
      exact hp j hj h
    · rintro ⟨⟨_,he⟩,hp⟩
      change W x n = k at he
      refine ⟨⟨?_, by rwa [he]⟩, he⟩
      intro j hj h
      rw [←code_pref h]
      exact hp j hj h
  have hi : Set.InjOn (code n) (↑(samples n k b) : Set ℕ) :=
    (code_inj n b).mono (show ↑(samples n k b) ⊆ (↑(Ico b (b+2^n)) : Set ℕ) from
      fun _ hx => (mem_filter.mp hx).1)
  rw [←card_image_of_injOn hi]
  congr 1
  ext s
  constructor
  · intro hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    exact (h x (mem_filter.mp hx).1).mp (mem_filter.mp hx).2
  · intro hs
    have hs' : s ∈ (range n).powerset :=
      mem_powerset.mpr (mem_powersetCard.mp (mem_filter.mp hs).1).1
    rw [←code_all n b] at hs'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs'
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,(h x hx).mpr hs⟩,rfl⟩

def spin (n : ℕ) (p : ℕ × Finset ℕ) := rot n p.1 p.2

lemma cover {n k : ℕ} (hn : 0 < n) (hk : 2^n < 3^k) :
    ((range n ×ˢ goods n k).image (spin n)) = (range n).powersetCard k := by
  ext s
  constructor
  · intro hs
    obtain ⟨⟨i,t⟩,hi,rfl⟩ := mem_image.mp hs
    obtain ⟨hi,ht⟩ := mem_product.mp hi
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
    exact mem_powersetCard.mpr ⟨filter_subset _ _,(rot_card (mem_range.mp hi) hsub).trans hcard⟩
  · intro hs
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
    obtain ⟨a,ha,hg⟩ := good_rotation hn (s := s) (by rwa [pref_total hsub,hcard])
    refine mem_image.mpr ⟨((n-a) % n,rot n a s), mem_product.mpr
      ⟨mem_range.mpr (Nat.mod_lt _ hn), mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨filter_subset _ _,(rot_card ha hsub).trans hcard⟩,hg⟩⟩,?_⟩
    change rot n ((n-a) % n) (rot n a s) = s
    rw [rot_comp hn, Nat.add_mod_mod, Nat.add_sub_of_le ha.le, Nat.mod_self, rot_zero hsub]

end EscapeEqualityCore



namespace EscapeEqualityCore
open Finset
open scoped Classical

def Record (n k : ℕ) := ∀ j h : ℕ, 0 < j → j < n → h ≤ j →
  2^j < 3^h → 3^k * 2^j ≤ 3^h * 2^n

lemma unique_rot {n k a : ℕ} (hr : Record n k) (ha : 0 < a) (han : a < n)
    {s : Finset ℕ} (hs : s ∈ goods n k) (hg : Good n (rot n a s)) : False := by
  obtain ⟨hs, hgood⟩ := mem_filter.mp hs
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
  have hb : pref s a ≤ a := by
    rw [pref_card]
    exact (card_le_card inter_subset_left).trans (card_range _).le
  have hrec := hr a (pref s a) ha han hb (hgood a ha han.le)
  have hsum := rot_sum han (show n-a ≤ n by omega) s
  rw [Nat.add_sub_of_le han.le,loop_small le_rfl,pref_total hsub,hcard] at hsum
  have htail := hg (n-a) (by omega) (by omega)
  have hlt : 3^(pref s a)*2^n < 3^k*2^a := by
    calc
      _ = 3^(pref s a)*2^a*2^(n-a) := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le han.le]
      _ < 3^(pref s a)*2^a*3^(pref (rot n a s) (n-a)) :=
        Nat.mul_lt_mul_of_pos_left htail (by positivity)
      _ = _ := by rw [← hsum, pow_add]; ring
  exact hlt.not_ge hrec

lemma undo {n a : ℕ} (ha : a < n) {s : Finset ℕ} (hs : s ⊆ range n) :
    rot n (n-a) (rot n a s) = s := by
  rw [rot_comp (by omega), Nat.add_sub_of_le ha.le, Nat.mod_self, rot_zero hs]

lemma spin_inj {n k : ℕ} (hn : 0 < n) (hr : Record n k) :
    Set.InjOn (spin n) (↑(range n ×ˢ goods n k) : Set (ℕ × Finset ℕ)) := by
  have hstop (a b : ℕ) (hab : a < b) (hb : b < n) (s t : Finset ℕ)
      (hs : s ∈ goods n k) (ht : t ∈ goods n k) (he : rot n a s = rot n b t) : False := by
    have h₁ := congrArg (rot n (n-a)) he
    rw [undo (by omega) (mem_powersetCard.mp (mem_filter.mp hs).1).1,
      rot_comp hn, show b+(n-a) = n+(b-a) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (show b-a < n by omega)] at h₁
    exact unique_rot hr (show 0 < b-a by omega) (by omega) ht (h₁ ▸ (mem_filter.mp hs).2)
  rintro ⟨a,s⟩ ha ⟨b,t⟩ hb he
  obtain ⟨ha,hs⟩ := mem_product.mp ha
  obtain ⟨hb,ht⟩ := mem_product.mp hb
  have ha' : a < n := mem_range.mp ha
  have hb' : b < n := mem_range.mp hb
  change rot n a s = rot n b t at he
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact (hstop a b hab hb' s t hs ht he).elim
  · have hh := congrArg (rot n (n-a)) he
    rw [undo ha' (mem_powersetCard.mp (mem_filter.mp hs).1).1,
      undo ha' (mem_powersetCard.mp (mem_filter.mp ht).1).1] at hh
    exact Prod.ext rfl hh
  · exact (hstop b a hba ha' t s ht hs he.symm).elim

def runs (j h r : ℕ) := range h ∪ Ico j (j+r)

lemma runs_card {j h : ℕ} (hj : h ≤ j) (r : ℕ) : (runs j h r).card = h+r := by
  have hd : Disjoint (range h) (Ico j (j+r)) := by
    rw [disjoint_left]
    intro i hi hi'
    exact (mem_range.mp hi).not_ge (hj.trans (mem_Ico.mp hi').1)
  rw [runs,card_union_of_disjoint hd,card_range,Nat.card_Ico]
  omega

lemma first_good {j h : ℕ} (hp : 2^j < 3^h) {i : ℕ} (hi : 0 < i) (hij : i ≤ j) :
    2^i < 3^(min i h) := by
  rcases le_total i h with he | he
  · rw [min_eq_left he]
    exact Nat.pow_lt_pow_left (by decide) hi.ne'
  · rw [min_eq_right he]
    exact (Nat.pow_le_pow_right (by decide) hij).trans_lt hp

lemma runs_good {j m h r : ℕ} (hj : h ≤ j) (hu : 2^j < 3^h) (hv : 2^m < 3^r) :
    Good (j+m) (runs j h r) := by
  intro i hi hin
  rw [pref_card]
  by_cases hij : i ≤ j
  · have he : range i ∩ runs j h r = range (min i h) := by
      ext x
      simp only [runs,mem_inter,mem_range,mem_union,mem_Ico]
      omega
    rw [he, card_range]
    exact first_good hu hi hij
  · have he : range i ∩ runs j h r = runs j h (min (i-j) r) := by
      ext x
      simp only [runs,mem_inter,mem_range,mem_union,mem_Ico]
      omega
    rw [he, runs_card hj, pow_add]
    calc
      2^i = 2^j * 2^(i-j) := by rw [←pow_add, Nat.add_sub_of_le (by omega)]
      _ < 3^h * 3^(min (i-j) r) :=
        Nat.mul_lt_mul_of_lt_of_lt hu (first_good hv (by omega) (by omega))

lemma runs_spin {j m h r : ℕ} (hj : h ≤ j) (hm : r ≤ m) :
    rot (j+m) j (runs j h r) = runs m r h := by
  ext i
  simp only [rot,runs,mem_filter,mem_range,mem_union,mem_Ico]
  by_cases hi : j+i < j+m
  · rw [Nat.mod_eq_of_lt hi]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : j+m ≤ j+i)]
    by_cases hin : i < j+m
    · rw [Nat.mod_eq_of_lt (by omega : j+i-(j+m) < j+m)]
      omega
    · omega

end EscapeEqualityCore

namespace EscapeEqualityCore
open Finset
open scoped Classical

lemma runs_mem {j m h r : ℕ} (hj : h ≤ j) (hm : r ≤ m) (hu : 2^j < 3^h) (hv : 2^m < 3^r) :
    runs j h r ∈ goods (j+m) (h+r) := by
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,runs_card hj _⟩,runs_good hj hu hv⟩
  intro x hx
  simp only [runs, mem_union, mem_range, mem_Ico] at hx
  exact mem_range.mpr (by omega)

lemma blocked {j m h r : ℕ} (hp : 0 < j) (hq : 0 < m)
    (hj : h ≤ j) (hm : r ≤ m) (hu : 2^j < 3^h) (hv : 2^m < 3^r)
    (hinj : Set.InjOn (spin (j+m))
      (↑(range (j+m) ×ˢ goods (j+m) (h+r)) : Set (ℕ × Finset ℕ))) : False := by
  have h₁ := runs_mem hj hm hu hv
  have h₂ := runs_mem hm hj hv hu
  rw [Nat.add_comm m j, Nat.add_comm r h] at h₂
  have he : spin (j+m) (j,runs j h r) = spin (j+m) (0,runs m r h) := by
    change rot (j+m) j (runs j h r) = rot (j+m) 0 (runs m r h)
    rw [runs_spin hj hm, rot_zero (mem_powersetCard.mp (mem_filter.mp h₂).1).1]
  have ha := hinj (mem_product.mpr ⟨mem_range.mpr (by change j < j+m;omega),h₁⟩)
    (mem_product.mpr ⟨mem_range.mpr (by change 0 < j+m;omega),h₂⟩) he
  exact hp.ne' (congrArg Prod.fst ha)

lemma record_of_inj {n k : ℕ} (hkn : k ≤ n)
    (hinj : Set.InjOn (spin n) (↑(range n ×ˢ goods n k) : Set (ℕ × Finset ℕ))) :
    Record n k := by
  intro j h hp hj hle hu
  by_contra! hh
  have hhk : h < k := by
    by_contra! h
    exact hh.not_ge (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h)
      (Nat.pow_le_pow_right (by decide) hj.le))
  have hv : 2^(n-j) < 3^(k-h) := by
    have hm : 3^h*2^j*2^(n-j) < 3^h*2^j*3^(k-h) := by
      calc
        _ = 3^h*2^n := by rw [mul_assoc, ←pow_add, Nat.add_sub_of_le hj.le]
        _ < 3^k*2^j := hh
        _ = _ := by rw [mul_right_comm (3^h), ←pow_add, Nat.add_sub_of_le hhk.le]
    exact Nat.lt_of_mul_lt_mul_left hm
  let r := min (n-j) (k-h)
  have hr : 2^(n-j) < 3^r := by
    unfold r
    rcases le_total (n-j) (k-h) with e|e
    · rw [min_eq_left e]
      exact Nat.pow_lt_pow_left (by decide) (by omega)
    · rwa [min_eq_right e]
  have hu' : 2^j < 3^(k-r) :=
    hu.trans_le (Nat.pow_le_pow_right (by decide) (by unfold r;omega))
  apply blocked hp (show 0 < n-j by omega) (show k-r ≤ j by unfold r;omega)
    (show r ≤ n-j from min_le_left _ _) hu' hr
  rwa [Nat.add_sub_of_le hj.le, Nat.sub_add_cancel (show r ≤ k by unfold r;omega)]

lemma exact_count {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) (hk : 2^n < 3^k) :
    n*(goods n k).card = n.choose k ↔ Record n k := by
  have h : Set.InjOn (spin n) (↑(range n ×ˢ goods n k) : Set (ℕ × Finset ℕ)) ↔
      n*(goods n k).card = n.choose k := by
    rw [←card_image_iff, cover hn hk, card_powersetCard, card_product, card_range]
    exact eq_comm
  exact h.symm.trans ⟨record_of_inj hkn, spin_inj hn⟩

end EscapeEqualityCore



theorem Conjectures.Collatz.EscapeRotationEquality : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let S : ℕ → ℕ → Prop := fun x n => ∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x; let W : ℕ → ℕ → ℕ := fun x n => ((Finset.range n).filter (fun i => T^[i] x % 2 = 1)).card; let G : ℕ → ℕ → Prop := fun x n => S x n ∧ (∀ i : ℕ, i ≤ n → x ≤ T^[i] x) ∧ T^[n] x ≤ 4 * x; ∀ n k b : ℕ, 0 < n → k ≤ n → 2 ^ n < 3 ^ k → 3 ^ k < 4 * 2 ^ n → 2 * n * 2 ^ n ≤ b → (n * ((Finset.Ico b (b + 2 ^ n)).filter (fun x => G x n ∧ W x n = k)).card = n.choose k ↔ (∀ j h : ℕ, 0 < j → j < n → h ≤ j → 2 ^ j < 3 ^ h → 3 ^ k * 2 ^ j ≤ 3 ^ h * 2 ^ n)))) := by
  classical
  intro t0 s0 w0 g0 n k b hn hkn hk hu hb
  have h : n*(samples n k b).card = n.choose k ↔ Record n k := by
    rw [counts hn hu hb, exact_count hn hkn hk]
  convert h using 4
  ext x
  rw [Finset.mem_filter,samples,Finset.mem_filter]
  rfl
  exact Iff.rfl
