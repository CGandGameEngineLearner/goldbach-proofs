import Conjectures.TriangleLogSaving.Dn03.Sieve

namespace DN03

def normH (rev : Bool) (h : ℕ) := if rev then h else min h (k-h)

def hxCode (rev : Bool) (a x : ℕ) :=
  if rev then (x+a) % k else
    let z := (k+x-a) % k
    min z (k-z)

def disp (rev neg wr : Bool) (a r : ℕ) :=
  let t := if rev then 3753750000 + (k+a-r) % k else
    if neg then 3753750000 + 3400251854 - (r+a) % k else
      3753750000 + (k+r-a) % k
  t - (if wr then k else 0)

def shb (f : Bool → ℕ → ℕ) (neg : Bool) (t i : ℕ) :=
  let x := t+i
  let b := f neg (x % 15015)
  let y := x / 15015
  if 250000 ≤ y then b >>> (y-250000) else b <<< (250000-y)

def Apt (f : Bool → ℕ → ℕ) :=
   ∀ j ∈ A, (f false (j % 15015)).testBit (j / 15015) = true ∧
     (f true (15014 - j % 15015)).testBit (width-1-j / 15015) = true

private lemma at_shift {f : Bool → ℕ → ℕ} {neg : Bool} {x z t : ℕ}
    (eq : z + 3753750000 = x + t)
    (hz : (f neg (z % 15015)).testBit (z / 15015) = true) :
    (shb f neg t (x % 15015)).testBit (x / 15015) = true := by
  have rem : (t + x % 15015) % 15015 = z % 15015 := by omega
  have quot : (t + x % 15015) / 15015 + x / 15015 = z / 15015 + 250000 := by omega
  unfold shb
  dsimp only
  rw [rem]
  split
  · rw [Nat.testBit_shiftRight,
      show (t + x % 15015) / 15015 - 250000 + x / 15015 = z / 15015 by omega]
    exact hz
  · rw [Nat.testBit_shiftLeft]
    have ge : 250000 - (t + x % 15015) / 15015 ≤ x / 15015 := by omega
    have sub : x / 15015 - (250000 - (t + x % 15015) / 15015) = z / 15015 := by omega
    simp [ge,sub,hz]

private lemma mirrored {f : Bool → ℕ → ℕ} (hf : Apt f) {y : ℕ} (hy : y ∈ A) :
    (f true ((3400251854-y) % 15015)).testBit ((3400251854-y) / 15015) = true := by
  have hw := (coverA hy).1
  unfold width at hw
  rw [show (3400251854-y) % 15015 = 15014 - y % 15015 by omega,
      show (3400251854-y) / 15015 = width-1-y / 15015 by unfold width; omega]
  exact (hf y hy).2

private lemma index_lt {i : ℕ} (hi : i ∈ A) : i < k :=
  Finset.mem_range.mp (Finset.mem_filter.mp hi).1

private lemma code_eq {h a x : ℕ} (hh : h < k) (ha : a < k) (hx : x < k) (hxa : x ≠ a)
    (hp : (a+h) % k = x ∨ (x+h) % k = a) :
    normH false h = hxCode false a x := by
  simp only [normH,hxCode,Bool.false_eq_true,ite_false]
  have hk : k = 3486784401 := rfl
  simp only [hk] at hh ha hx hp ⊢
  rcases hp with hp | hp
  · have hr : (3486784401 + x - a) % 3486784401 = h := by omega
    rw [hr]
  · have hr : (3486784401 + x - a) % 3486784401 = 3486784401 - h := by omega
    rw [hr, Nat.sub_sub_self hh.le, min_comm]

private lemma direct {x y a r : ℕ} (hx : x < k)
    (he : (x + (k+r-a) % k) % k = y) :
    ∃ w : Bool, y + 3753750000 = x + disp false false w a r := by
  have hk : k = 3486784401 := rfl
  by_cases hw : x + (k+r-a) % k < k
  · refine ⟨false,?_⟩
    simp only [disp,Bool.false_eq_true,ite_false,hk] at hx he hw ⊢
    omega
  · refine ⟨true,?_⟩
    simp only [disp,Bool.false_eq_true,ite_false,ite_true,hk] at hx he hw ⊢
    omega

private lemma flipped {x y a r : ℕ} (hx : x < k) (hy : y / 15015 < width)
    (he : (x+y) % k = (r+a) % k) :
    ∃ w : Bool, (3400251854-y) + 3753750000 = x + disp false true w a r := by
  have hk : k = 3486784401 := rfl
  by_cases hw : x+y < k
  · refine ⟨false,?_⟩
    simp only [disp,Bool.false_eq_true,ite_false,ite_true,hk,width] at hx hy he hw ⊢
    omega
  · refine ⟨true,?_⟩
    simp only [disp,Bool.false_eq_true,ite_false,ite_true,hk,width] at hx hy he hw ⊢
    omega

private lemma axis {x y a r : ℕ} (hx : x < k)
    (he : (x + (k+a-r) % k) % k = y) :
    ∃ w : Bool, y + 3753750000 = x + disp true false w a r := by
  obtain ⟨w,hw⟩ := direct hx he
  exact ⟨w,hw⟩

private lemma trans_eq {x y a r h : ℕ} (hy : y < k)
    (ha : a < k) (hr : r < k)
    (ca : (a+h) % k = x ∨ (x+h) % k = a)
    (cr : (r+h) % k = y ∨ (y+h) % k = r) :
    (x + (k+r-a) % k) % k = y ∨ (x+y) % k = (r+a) % k := by
  have hk : k = 3486784401 := rfl
  simp only [hk] at hy ha hr ca cr ⊢
  rcases ca with ca|ca <;> rcases cr with cr|cr
  · left; omega
  · right; omega
  · right; omega
  · left; omega

private lemma reflect_eq {x y a r h : ℕ} (hy : y < k) (hr : r < k)
    (ca : (x+a) % k = h) (cr : (y+r) % k = h) :
    (x + (k+a-r) % k) % k = y := by
  have hk : k = 3486784401 := rfl
  simp only [hk] at hy hr ca cr ⊢
  omega

private lemma one_align {f : Bool → ℕ → ℕ} (hf : Apt f)
    {rev : Bool} {h a x r : ℕ} (ha : a < k) (hx : x < k)
    (ca : if rev then (x+a) % k = h else ((a+h) % k = x ∨ (x+h) % k = a))
    (hr : Live rev h r) : ∃ b u : Bool, (rev = true → b = false) ∧
      (shb f b (disp rev b u a r) (x % 15015)).testBit (x / 15015) = true := by
  obtain ⟨hr,y,hy,_,cr⟩ := hr
  cases rev with
  | false =>
    rcases trans_eq (index_lt hy) ha (index_lt hr) ca cr with he | he
    · obtain ⟨w,hw⟩ := direct hx he
      exact ⟨false,w,fun _ => rfl,at_shift hw (hf _ hy).1⟩
    · obtain ⟨w,hw⟩ := flipped hx (coverA hy).1 he
      exact ⟨true,w,by simp,at_shift hw (mirrored hf hy)⟩
  | true =>
    obtain ⟨w,hw⟩ := axis hx (reflect_eq (index_lt hy) (index_lt hr) ca cr)
    exact ⟨false,w,fun _ => rfl,at_shift hw (hf _ hy).1⟩

lemma align {f : Bool → ℕ → ℕ} (hf : Apt f)
    {rev : Bool} {h a r l : ℕ} (hh : h < k)
    (ha : Live rev h a) (hr : Live rev h r) (hl : Live rev h l) :
    ∃ (x : ℕ) (b c u v : Bool), x ∈ A ∧ x ≠ a ∧ normH rev h = hxCode rev a x ∧
      (rev = true → b = false ∧ c = false) ∧
      (shb f b (disp rev b u a r) (x % 15015)).testBit (x / 15015) = true ∧
      (shb f c (disp rev c v a l) (x % 15015)).testBit (x / 15015) = true := by
  obtain ⟨ha,x,hx,hxa,ca⟩ := ha
  obtain ⟨b,u,hb,hbr⟩ := one_align hf (index_lt ha) (index_lt hx) ca hr
  obtain ⟨c,v,hc,hcl⟩ := one_align hf (index_lt ha) (index_lt hx) ca hl
  refine ⟨x,b,c,u,v,hx,hxa,?_,(fun he => ⟨hb he,hc he⟩),hbr,hcl⟩
  cases rev with
  | false => exact code_eq hh (index_lt ha) (index_lt hx) hxa ca
  | true => exact (show (x+a) % k = h from ca).symm

end DN03
