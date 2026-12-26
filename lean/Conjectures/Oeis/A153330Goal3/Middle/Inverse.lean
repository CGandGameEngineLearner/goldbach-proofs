import Conjectures.Oeis.A153330Goal3.Middle.Keys
import Conjectures.Oeis.A153330Goal3.Middle.Ramp

-- SPDX-License-Identifier: Apache-2.0
namespace A153330Goal3Proof

namespace Strata.Mid
variable {x y z a b c p d i : ℕ}

theorem orbit_unit (hx : x % 3 ≠ 0) (i : ℕ) : shortcutOrbit x i % 3 ≠ 0 := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [shortcutOrbit_succ']
    exact shortcutStep_not_three_of_not_three ih

theorem shortcut_affine (x t : ℕ) :
    shortcutStep (x+2*t) = shortcutStep x + 3^(x % 2)*t := by
  unfold shortcutStep
  rcases Nat.mod_two_eq_zero_or_one x with h|h <;>
    rw [show (x+2*t) % 2=x % 2 by omega,h] <;> norm_num <;> omega

theorem affine (a k : ℕ) (hc : 2^k ∣ c) :
    ∃ g, ∀ j : ℕ, shortcutOrbit (a+c*j) k = shortcutOrbit a k + g*j := by
  induction k generalizing a c with
  | zero => exact ⟨c,fun _ => rfl⟩
  | succ k ih =>
    rw [pow_succ'] at hc
    obtain ⟨b,rfl⟩ := hc
    obtain ⟨g,hg⟩ := ih (shortcutStep a) (c:=3^(a % 2)*(2^k*b))
      ⟨3^(a % 2)*b,by ring⟩
    refine ⟨g,?_⟩
    intro j
    rw [shortcutOrbit_succ,shortcutOrbit_succ,show 2*2^k*b*j = 2*(2^k*b*j) by ring,
      shortcut_affine,← mul_assoc (3^(a % 2)),hg]

theorem linear (hc : 2^p ∣ c) (h0 : shortcutOrbit b p = a)
    (h1 : shortcutOrbit (b+c) p = a+2187) (t : ℕ) :
    shortcutOrbit (b+c*t) p = a+2187*t := by
  obtain ⟨g,hg⟩ := affine b p hc
  have he := hg 1
  rw [mul_one,mul_one,h0,h1] at he
  rw [hg,h0,show g = 2187 by omega]

theorem lookup_ok (hy : y % 3 ≠ 0) :
    scale (y % 2187) ≤ 2187 ∧
    ∃ p ≤ 9, ∃ z, z % 3 ≠ 0 ∧ shortcutOrbit z p = y ∧
      z*2187 ≤ y*scale (y % 2187) := by
  let r := y % 2187
  let t := y/2187
  have hr : r % 3 ≠ 0 := by unfold r; omega
  have he : r + 2187*t = y := by unfold r t; omega
  have hk : goodKey r = true := keyCheck ⟨r,by unfold r; omega⟩ hr
  simp only [goodKey,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨hc,hp⟩,hz⟩,hb⟩,hd⟩,hs⟩,h0⟩,h1⟩ := hk
  refine ⟨hc,length r,hp,source r+scale r*t,?_,?_,?_⟩
  · rw [Nat.add_mod,Nat.mul_mod,hz,zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
    exact hb
  · exact (linear (Nat.dvd_of_mod_eq_zero hd) h0 h1 t).trans he
  · change (source r+scale r*t)*2187 ≤ y*scale r
    calc
      _ = source r*2187 + 2187*t*scale r := by ring
      _ ≤ r*scale r + 2187*t*scale r := Nat.add_le_add_right hs _
      _ = _ := by rw [← add_mul,he]

def Merge (x : ℕ) : Prop :=
  ∃ d ≤ 600, ∃ p ≤ 9, ∃ z, z % 3 ≠ 0 ∧ z < x ∧ shortcutOrbit x d = shortcutOrbit z p ∧
    (8192+2*d)*z ≤ 8192*x

theorem short_merge (hx : 0 < x) (hd : d ≤ 21) (hp : p ≤ 9)
    (hz : z % 3 ≠ 0) (he : shortcutOrbit x d = shortcutOrbit z p)
    (hr : 1000*z ≤ 993*x) : Merge x := by
  refine ⟨d,by omega,p,hp,z,hz,by omega,he,?_⟩
  exact (Nat.mul_le_mul_right z (show 8192+2*d ≤ 8234 by omega)).trans (by omega)

theorem long_merge (hx : 0 < x) (hd : d ≤ 600) (hz : z % 3 ≠ 0)
    (he : shortcutOrbit x d = z) (hr : 4*z ≤ 3*x) : Merge x := by
  refine ⟨d,hd,0,by decide,z,hz,by omega,he,?_⟩
  exact (Nat.mul_le_mul_right z (show 8192+2*d ≤ 9392 by omega)).trans (by omega)

end Strata.Mid

namespace Strata.Mid
variable {x y z s c n t d i : ℕ} {v : Node}

theorem one_back (hn : 0 < n) (h : n % 9 = 2 ∨ n % 9 = 8) : Merge n := by
  let z := (2*n-1)/3
  refine short_merge (z:=z) (d:=0) (p:=1) hn (by decide) (by decide) ?_ ?_ ?_
  · unfold z; omega
  · change n = shortcutStep z
    rw [shortcutStep,ite_eq_left (show z % 2=1 by unfold z; omega)]
    unfold z; omega
  · unfold z; omega

theorem three_back (hn : 0 < n) (h : n % 27 = 13 ∨ n % 27 = 22) : Merge n := by
  let z := (8*n-5)/9
  refine short_merge (z:=z) (d:=0) (p:=3) hn (by decide) (by decide) ?_ ?_ ?_
  · unfold z; omega
  · change n = shortcutStep (shortcutStep (shortcutStep z))
    have hh : z % 2=1 := by unfold z; omega
    have ha : (3*z+1)/2 % 2=1 := by unfold z; omega
    have hb : (3*((3*z+1)/2)+1)/2 % 2=0 := by unfold z; omega
    simp only [shortcutStep,hh,ha,hb,ite_true,ite_eq_right (by decide : ¬ (0:ℕ)=1)]
    unfold z; omega
  · unfold z; omega

theorem remove (hn : 0 < n) (hu : n % 3 ≠ 0) :
    Merge n ∨ (n % 2=1 ∧ needed n = true) := by
  by_cases he : n % 2 = 0
  · have hi := orbit_unit hu 1
    left
    refine long_merge hn (by decide : 1 ≤ 600) hi rfl ?_
    change 4*shortcutStep n ≤ 3*n
    rw [shortcutStep,ite_eq_right (by omega)]
    omega
  by_cases ha : n % 9 = 2 ∨ n % 9 = 8
  · exact .inl (one_back hn ha)
  by_cases hb : n % 27 = 13 ∨ n % 27 = 22
  · exact .inl (three_back hn hb)
  right
  simp only [needed,Bool.and_eq_true,bne_iff_ne]
  omega

theorem limited (x : ℕ) (h : x < 2*3^s) : shortcutStep x < 3^(s+x % 2) := by
  rw [pow_add,shortcutStep]
  rcases Nat.mod_two_eq_zero_or_one x with he|he <;> rw [he] <;> norm_num <;> omega

theorem even_choice (x : ℕ) :
    (if x % 2 == 0 then x/2 else (3*x+1)/2) = shortcutStep x := by
  rw [shortcutStep]
  split <;> simp_all

theorem enlarge (he : y % 2 = x % 2) (h : 2^d*(y+1) ≤ 3^s*n + 3^d) :
    2^(d+1)*(shortcutStep y+1) ≤ 3^(s+x % 2)*n + 3^(d+1) := by
  have ht := Nat.pow_le_pow_left (by decide : 2 ≤ 3) d
  rw [pow_succ,pow_add,pow_succ,← he,mul_assoc (2^d)]
  rcases Nat.mod_two_eq_zero_or_one y with he|he
  · rw [he,pow_zero,mul_one]
    have ha : 2*(shortcutStep y+1) = y+1+1 := by rw [shortcutStep]; split <;> omega
    rw [ha,mul_add (2^d) (y+1),mul_one]
    omega
  · rw [he,pow_one]
    have ha : 2*(shortcutStep y+1) = 3*(y+1) := by rw [shortcutStep]; split <;> omega
    rw [ha,mul_left_comm (2^d) 3,show 3^s*3*n = 3*(3^s*n) by ring]
    omega

structure At (n t : ℕ) (v : Node) : Prop where
  sval : v.s ≤ v.d
  xval : v.x < 2^v.d
  yval : v.y < 3^v.s
  start : n = v.x+2^v.d*t
  now : shortcutOrbit n v.d = v.y+3^v.s*t
  bound : 2^v.d*(shortcutOrbit n v.d+1) ≤ 3^v.s*n + 3^v.d

theorem At.init (n : ℕ) : At n n ⟨0,0,0,0⟩ := by
  constructor <;> simp

theorem At.next (h : At n (i+2*t) v) (hi : i ≤ 1) : At n t (child v i) := by
  let w := v.y+i*3^v.s
  have hw : w < 2*3^v.s := by
    have := Nat.mul_le_mul_right (3^v.s) hi
    have := h.yval
    unfold w; omega
  have hx := Nat.mul_le_mul_right (2^v.d) hi
  have he : shortcutOrbit n v.d = w+2*(3^v.s*t) := by
    rw [h.now]; unfold w; ring
  have hd : shortcutOrbit n v.d % 2 = w % 2 := by rw [he]; omega
  dsimp only [child]
  rw [even_choice]
  refine ⟨?_,?_,limited w hw,?_,?_,?_⟩
  all_goals dsimp only
  · have := h.sval; omega
  · have := h.xval; rw [pow_succ]; omega
  · rw [h.start,pow_succ]; ring
  · rw [shortcutOrbit_succ',he,shortcut_affine,pow_add]
    unfold w; ring
  · rw [shortcutOrbit_succ']; exact enlarge hd h.bound

end Strata.Mid

namespace Strata.Mid
variable {x y z s c n t d k : ℕ} {v : Node}

theorem gain (hn : 16777216 < n) (hd : d ≤ 21)
    (hb : 2^d*(y+1) ≤ 3^s*n + 3^d)
    (hc : c ≤ 2187) (hs : c*100*3^s ≤ 99*2187*2^d) (hz : z*2187 ≤ y*c) :
    1000*z ≤ 993*n := by
  have hq : 3^d ≤ 5000*2^d := by
    have ht : ∀ j : Fin 22, 3^j.val ≤ 5000*2^j.val := by decide +kernel
    exact ht ⟨d,by omega⟩
  have he : 2^d*y ≤ 3^s*n + 3^d := (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans hb
  have hw : z*2187*100 ≤ 99*2187*n+5000*2187*100 := by
    apply le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
    calc
      _ ≤ 2^d*(y*c*100) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hz)
      _ = (2^d*y)*c*100 := by ring
      _ ≤ (3^s*n+3^d)*c*100 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ he)
      _ = c*100*3^s*n + 3^d*c*100 := by ring
      _ ≤ 99*2187*2^d*n + (5000*2^d)*2187*100 :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hs) (Nat.mul_le_mul_right _ (Nat.mul_le_mul hq hc))
      _ = _ := by ring
  omega

theorem closed_ok (hn : 16777216 < n) (hu : n % 3 ≠ 0) (hd : v.d ≤ 21)
    (ha : At n t v) (hc : closed v = true) : Merge n := by
  have hx := orbit_unit hu v.d
  rw [closed,decide_eq_true_eq] at hc
  split at hc
  next hf =>
    refine short_merge (by omega) hd (by decide : 0 ≤ 9) hx rfl ?_
    exact gain hn hd ha.bound le_rfl hc le_rfl
  next hf =>
    have he : shortcutOrbit n v.d % 2187 = v.y % 2187 := by
      have h : 2187 ∣ 3^v.s := pow_dvd_pow 3 (show 7 ≤ v.s by omega)
      rw [ha.now,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left h t),
        Nat.add_zero,Nat.mod_mod]
    rw [← he] at hc
    obtain ⟨hs,p,hp,z,hz,he',hr⟩ := lookup_ok hx
    exact short_merge (by omega) hd hp hz he'.symm (gain hn hd ha.bound hs hc hr)

theorem leaf_merge (hn : 16777216 < n) (hu : n % 3 ≠ 0) (hb : n ≤ 86973087744)
    (ho : n % 2 = 1) (hk : needed n = true) (ha : At n t v)
    (hd : v.d = 21) (hl : leaf v.x v.y v.s = true) : Merge n := by
  have hs := ha.sval
  have he := ha.start
  rw [hd] at he
  have he' : n = v.x + pow*t := he
  have hh := ha.xval
  rw [hd] at hh
  have hv := leaf_ok (x:=v.x) (k:=t) hh ha.yval (by omega) (by omega) (by rwa [← he']) hl
  rw [← he',← ha.now] at hv
  obtain ⟨j,hj,he⟩ := hv
  rw [← shortcutOrbit_add] at he
  exact long_merge (by omega) (by omega : v.d+j ≤ 600) (orbit_unit hu _) rfl (by omega)

theorem inspect_ok (hn : 16777216 < n) (hu : n % 3 ≠ 0) (hb : n ≤ 86973087744)
    (ho : n % 2 = 1) (hk : needed n = true) (ha : At n t v)
    (hd : v.d+k = 21) (hc : inspect k v = true) : Merge n := by
  induction k generalizing v t with
  | zero =>
    rw [inspect,Bool.or_eq_true] at hc
    exact hc.elim (closed_ok hn hu (by omega) ha) (leaf_merge hn hu hb ho hk ha (by omega))
  | succ k ih =>
    rw [inspect,Bool.or_eq_true,Bool.and_eq_true] at hc
    rcases hc with hh|⟨hl,hr⟩
    · exact closed_ok hn hu (by omega) ha hh
    rcases Nat.mod_two_eq_zero_or_one t with he|he
    · rw [show t = 0+2*(t/2) by omega] at ha
      exact ih (ha.next (by decide)) (by simp only [child]; omega) hl
    · rw [show t = 1+2*(t/2) by omega] at ha
      exact ih (ha.next (by decide)) (by simp only [child]; omega) hr

theorem tree_ok (hc : inspect 21 ⟨0,0,0,0⟩ = true)
    (hn : 16777216 < n) (hu : n % 3 ≠ 0) (hb : n ≤ 86973087744) : Merge n := by
  rcases remove (by omega : 0 < n) hu with he|⟨ho,hk⟩
  · exact he
  · exact inspect_ok hn hu hb ho hk (At.init n) rfl hc

end Strata.Mid

end A153330Goal3Proof
