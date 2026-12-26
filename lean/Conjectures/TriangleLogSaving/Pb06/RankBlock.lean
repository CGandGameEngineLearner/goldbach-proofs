import Conjectures.TriangleLogSaving.Ow05.Positive
import Conjectures.TriangleLogSaving.Ow05.Label
import Conjectures.TriangleLogSaving.Pb06.Mask
import Conjectures.TriangleLogSaving.Pb06.Master

namespace F.Cup.PB06
open Finset

namespace Obstruction

-- A signed integer in each 20-bit field, with a bias of 2^19.
-- The index 0 denotes the exceptional trial, the others a deleted master row.
private def packedDir (j : ℕ) : ℕ :=
  if j = 2 then 0x8045c833377fba47d9007ccc97e21281dee7fff17c71082700815c27fcd17ea3e7d7e97cbea8032f8000f7b98382a9e800007d562800008467d8276f839757c68b7cbdb838f07ab1582a857d89180dec8000f7bfa1820df7d5697bfa0827007eb2b82d2280000800008032f80c537e1a5828177eb247d900834167e6d0800007ea3e7fba48045c800008333781dee7f214815c27d5628000f82a9e7fff1834168467d840607fcd17d066834258405f7b9837e2127d891838f07d900800007c7107d57b7ea3e807d68276f7d2de7df217cbea8032f7fff17f3ad82a977fba47ccc97d5627c68b83975833378000082817854eb8000f819307fcd18045c7fff183425814d58341681dee814dc82a9e7cbea8467d8405f7df218016c7626f7d57b7f9e37c68b82a97781a77d891783cb8000080000847a27ce208397583dd182a97872d0854eb8276f838f07c7107d5697d2de828467c09c814d58a4ea7fff1788b287c35840607fa47819307f3ad7aa5e7faf17ec5d7e9557c3227a2ca851c6800007911b7f15880b267b655854eb8552684b377e48d800007d304842c0838f0879d6782b5814dc731c584cc2 else
  if j = 4 then 0x92558869d36daa877ac87962d815667ea9a6b1f583b8c885387b5aa7240584a567a8197f4768dbfb94e0b652eb881568000077eaa800009ad157a55b897ad768536a66b7c4747563d79b8d85aa58f1bc94e0b594dd81653803597c900885387b9039192680000800008dbfb77e87861d9857e77345477ac880b8a737448000084a566daa89255880000869d37ea9a70e447b5aa77eaa94e0b881566b1f580b8a9ad1583700724056cf0e95995a6b23652eb8156685aa57c47477ac88000083b8c8647384a566c3ee7a55b6e6da7e9ad7f4768dbfb6b1f5881797fca76daa87962d77eaa76853897ad869d380000857e78a9c394e0b8c8bc72405925586b1f595995846fd80b8a7ea9a8cbac881567f4769ad15a6b237e9ad8ff048190386473689eb768537fca76cf8785aa56fccb80000800007f0ae7c4fc897ad9bd05978576a8d88a9c37a55b7c47483b8c803596e6daa134a885b8846fda75ea6b1f56dc329033583700729af8c8bc881798abf28659577f25658c984ad681566745e2800005a21b849007352a814c98a9c372ff275d536c1b180000812c484be47c4748b46e4f5f98cbac75ac990392 else
  if j = 8 then 0x8530a8349c7acf67c45d7cb64812ba7ed467a91b7fe6383ba380bdb7f68c7f425849da80dff80974856e5787f1809b0800007f650800008780f8003c83e467c1ba787a48019d7b1757bac87ffc483e55856e573943834e97d8337ea7583ba37e40e80fbb80000800008097482e8b7c9397b6268022b7c45d7f2017dcf2800007f4257acf68530a800008349c7ed467c1ab80bdb7f650856e5809b07a91b7f2018780f8158b7f68c7bc418785c8c6bd787f1812ba7ffc48019d7c45d800007fe63845387f4257cd868003c7f0457cb1780dff809747a91b7d175827cd7acf67cb647f6507c1ba83e468349c800007b62684e8b856e58230e7f68c8530a7a91b8785c81bf27f2017ed467fdd5809b080dff8780f8c6bd7cb177d0dc844568453879d7c7c1ba827cd7a0a67ffc4792e080000800007e5ce8260d83e4689150827cd7ba2984e8b8003c8019d7fe637d8337f045845bf8314381bf286f8f7a91b7c85a83daa8158b832ff8230e7d175833087f263815df778fc8193b812ba81d76800007964f7ec457e4f57ea0f84e8b7da987d06777f62800007c6d783eac8019d8588e7672b7fdd579a4d89afb else
  if j = 9 then 0xab5d87eb9b54a288ab308146597946686ba6273585c54754d08a942672fd756be6f8b1714be98d039d8cb5697b95946800006a6ba80000a96857cc4388e957716b53bf37a3ac7e26d77725833bd7a6249d8cb3b50d8192375b495fd78754d08048b89b7e800008000098d03677678c4699074f74ffc8ab308eb42856d480000756be54a28ab5d8800007eb9b686ba859dc8a9426a6ba9d8cb95946627358eb42a9685a0288672fd7ee36ac40dc4af35697b97946833bd7a3ac8ab308000085c54888db756be9031e7cc43764827e6dd714be98d0362735988998a4b754a28814656a6ba7716b88e957eb9b800009074f81d939d8cb7a92c672fdab5d862735ac40d7fb758eb42686ba8b00495946714bea9685c4af37e6dd6db048885b888db76c037716b8a4b76688f833bd6ad3380000800008224e886f488e95b446da20677699081d937cc437a3ac85c545df997648294302884107fb75b8bd26273558192952cda0288847ef7a92c988996a9328e6a5689c5550a1885fe9794677762800005826b828e854e926660981d938253245f135cb8980000a00cc826047a3ac9262e2b2498b00463c39a52ba else
  0x8070380b487f8fd7fea87f4b8800197ffe77fb247f3c1801587ffc67ed3c7ecc2800f9803e3812c4804dc7fc9980864800007f79c7f9ac803677f5a07f7c58083b7ff0780c3f7ff938015180a608052a804dc7f726808da7f1fd7f7d6801587f1c3801dd7f2508062a812c47fb24803aa7ff077f10e7fea87fc1d80019800008003a7f8fd807038065480b487ffe77fad68133e7f79c804dc808647fb247fc1d803678082a7ed3c80158800f9808da7fc998001980a6080c3f7fea880db07f3c17feaf8003a80e147f5a07fe237f726803e3812c47fb24804dc80e037f8fd7f4b87f79c8083b7fe1980b487f9d67ff078006d804dc7ffe77ed3c807037fb24800f980e3d7fc1d7ffe780ef280864803e380367808da7f7267fed0800e07feaf804c38083b80e037f72180a607fae98000080654807cd7fe237f7c57fec8808c7817908006d7f5a080c3f7f3c17f7397fe23814857f46580e3d7fad67fb247f4c8805178082a7ff097ffe7804dc7f0878103e805598029e7ffc5800197f23380db07e1f77f12c806e5806888006d8050d7f0247e9707f9d6805207ef3d7f2738071c7e9e280ef27f746801d6

private def digit (j x : ℕ) : ℕ := (packedDir j >>> (20 * x)) % 1048576

private def value (j m x : ℕ) : ℕ :=
  if m.testBit x then 1048576 - digit j x else digit j x

private def tally (j m : ℕ) : ℕ := ((List.range 171).map (value j m)).sum

private def direction (j x : ℕ) : ℝ := (digit j x : ℝ) - 524288

-- The tally is an unsigned sum. Subtracting the common bias once per
-- coordinate recovers precisely the signed linear functional on this row.
private theorem zero_of_tally {j m : ℕ} (h : tally j m = 89653248) :
    lin (paint m) (direction j) = 0 := by
  have hs : tally j m = ∑ x ∈ D, value j m x := by
    have hr : (List.range 171).toFinset = D := by ext i; simp [D]
    rw [← hr, List.sum_toFinset _ List.nodup_range]
    rfl
  calc
    lin (paint m) (direction j) = ∑ x ∈ D, ((value j m x : ℝ) - 524288) := by
      refine sum_congr rfl ?_
      intro x hx
      have bd : digit j x ≤ 1048576 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
      by_cases e : m.testBit x = true
      · simp only [paint, mem_filter, hx, e, and_self, ite_true, value, direction, Nat.cast_sub bd]
        push_cast
        ring
      · simp [paint, hx, e, value, direction]
    _ = 0 := by
      rw [sum_sub_distrib, ← Nat.cast_sum, ← hs, h, sum_const, D, card_range, nsmul_eq_mul]
      norm_num

private def dropRow (j : ℕ) : ℕ := if j = 0 then 137 else 27
private def triIndex (j : ℕ) : ℕ := if j = 0 then 20 else 0

private theorem facts :
    ∀ j ∈ ({0,4,2,8,9} : Finset ℕ), isTri (triIndex j) ∧
      dropRow j ∈ I \ L ∧ digit j 0 ≠ 524288 := by
  unfold isTri
  decide +kernel

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
private theorem check_base : ∀ j ∈ ({0,4,2,8,9} : Finset ℕ), ∀ i ∈ I \ L,
    i ∉ focus (triIndex j) → i ≠ dropRow j → tally j (code i) = 89653248 := by
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem check_master : ∀ j ∈ ({4,2,8,9} : Finset ℕ), ∀ i ∈ masterIx.erase j,
    tally j (extra i) = 89653248 := by
  decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
private theorem check_trial : ∀ i ∈ trial 3090 9 2639, tally 0 (extra i) = 89653248 := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 16384 in
private theorem check_mask : ∀ i ∈ (List.range 4777).filter harmlessMask.testBit,
    ∀ j ∈ ({4,2,8,9} : Finset ℕ), tally j (extra i) = 89653248 := by
  decide +kernel

private theorem not_safe_of_check {H : Finset (Finset ℕ)} {z : Finset ℕ → ℕ}
    (hz : Encodes H z) {j : ℕ} (hj : j ∈ ({0,4,2,8,9} : Finset ℕ))
    (hc : ∀ i ∈ H.image z, tally j (extra i) = 89653248) : ¬ safe pos (B ∪ H) := by
  intro s
  obtain ⟨ht, he, hd⟩ := facts j hj
  have he' : r (dropRow j) ∈ B ∪ H := mem_union_left _ (mem_image_of_mem r he)
  have hb : ∀ i ∈ I \ L, i ∉ focus (triIndex j) → r i ≠ r (dropRow j) →
      lin (r i) (direction j) = 0 := by
    intro i hi hf hn
    exact zero_of_tally (check_base j hj i hi hf (fun e => hn (congrArg r e)))
  have hh : ∀ C ∈ H, C ≠ r (dropRow j) → lin C (direction j) = 0 := by
    intro C hC _
    exact (flip_at (hz.2 C hC) _).mpr (zero_of_tally (hc _ (mem_image_of_mem z hC)))
  have h0 := safe_bound s ht he' hb hh 0 (by decide)
  apply hd
  unfold direction at h0
  exact_mod_cast (sub_eq_zero.mp h0)

end Obstruction

open Obstruction

theorem tail_not_safe {H : Finset (Finset ℕ)} {z : Finset ℕ → ℕ}
    (hz : Encodes H z) {j a : ℕ} (hj : j ∈ ({4,2,8,9} : Finset ℕ))
    (ha : harmlessMask.testBit a = true) (hs : H.image z ⊆ insert a (masterIx.erase j)) :
    ¬ safe pos (B ∪ H) := by
  refine not_safe_of_check hz (j := j) (mem_insert_of_mem hj) ?_
  intro i hi
  rcases mem_insert.mp (hs hi) with rfl | hm
  · have lt := (inside hz hi).1
    exact check_mask _ (List.mem_filter.mpr ⟨List.mem_range.mpr lt,ha⟩) j hj
  · exact check_master j hj i hm

theorem trial_not_safe {H : Finset (Finset ℕ)} {z : Finset ℕ → ℕ}
    (hz : Encodes H z) (hs : H.image z ⊆ trial 3090 9 2639) : ¬ safe pos (B ∪ H) := by
  exact not_safe_of_check hz (j := 0) (by decide) (fun i hi => check_trial i (hs hi))

end F.Cup.PB06
