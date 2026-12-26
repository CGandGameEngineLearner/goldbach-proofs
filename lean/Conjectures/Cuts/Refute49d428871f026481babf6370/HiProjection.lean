import Conjectures.TriangleLogSaving.Oe03.HiIncludes
namespace RH.Hi
open Finset hiding fold
open OE OE.Hi
variable {U Y : ℕ → ℕ} {S M : Finset ℕ}


/- For each of eight possible translations, the bits in a mask index
the 264 combinations of a pair of anchors, a preferred label, and
a translation. Nonzero intersection is needed. The final mask in every
group imposes no condition on the weight of the translation. -/

def chunk (j : ℕ) : ℕ := (0xf5b348cf6a37ad00723dac8ceb431bd2326726c76f9973a39b232773a552d5a000f5b348cf6abfad20723fadcfef471bf776e72eef6f9bf7f79b236773a55edfa10cf5b358df6a37ad80723dac8cebd31fd2336726c76f9973ab9b732773a752d5a200f5b34acf6e37ad05767dee9cfb433bd2b26767c76f9973a3bb232ff3a5d2f5a0a1f5b348cf6a37ad48723dbc8ceb435bda326fb6c76f9973a39b272773a552d5a000f5f7c9cfea37ef00f33dac8ceb439bd23a6726d7ffb973a39b232777f573d5a402f7b368cf7b77bd1072bdacaceb6b1bd2327726c76fdd7ba39b2ba77bad52d5b810fdbb4cef6a37ad027a3dac8ceb431bd2326726c76f9973a3dfa33773a552d5e040f58cb730e5cfa2ff8dcd93732b3ce4cdcd98d93890668c5c64dcd88c5552d5a000fdcdbf74e5dfb7ff9fdd93772b3ceccdcd98d93ab066ac5cf5fcd8aefdd3d5e062f58cb738e5cfa2ff8dcdd7fb2b3ce4cdcdb8db3890678c5c64dcdd8c5552f5a001f79cf730e5cfa2ff8dcd93736bfce5cdcd98d97992e68edd66dcf89c5752d7aa04f5aeb731e5cfa2ff8dcd93732b3de4cdcd98d9389466cc5c6cddd88d5552d5a000f58cb7b0ffefa2ffadcd93732b3ce4ffdf9df938907e8c7c64ded88c555ad5b018f58cb732e5cfeaffcded93733f3ef4cded98dd3cd8669c5e64dcdacc5576d5a480f58cb730e5cfa2ff8dcfbb73ab3ce6cdcddad9b891668d5c64dcd88c5552dda100ab734930da4d7d1f92cb6cb31ec0e4b2cd9b26d960696dac6b2cdb6daaad2a5000ab7349b8fb6f7d5f92ebeefb3ec8f4bbcd9b37d9617dedbc6b2edfedaaad6b7091bb734d34da4d7d1f9bcb6cb71ec0e4b2cd9b26d960696dae7bacdb6dbaad2ad040af736930da4d7d1f92cf7db39ee0e6b2cddfa6f960697fec6b2dfb6daaad3e5904ab734932decd7d1f92cb6cb31ec6e4b2cd9b66d968eb6dac6b2cdb6daaad2a5000abfbc970da5dff9fd2cb6cb31ec0e4b2ed9b26df70696dac6f3cdb7feaef2a5402eb734b31da4d7d3fb6db6cb31ec1ecf6dfbb2ed966696dac6b2cdb6dabbdaa5028ab775930da4d7d1f92cb6cb35fd0e5b2cd9b26d9e0696dadeb6cdb6daead2a5200ab4cb6cf55b572e06d3b534cdebf1bad3264d9269f96925394d324925aad2a5000ef4ef6cf55b5fbe2ef3b534cdfff9fad3b64d936df96da5b96f3a4d37eedaa5e00ab4cb6cf55b572e06d3f5b6ddebf1baf32e4d9a69f96937794d324925aad3a5100bb6cbeefd5b572e07dfb534cfebf7bad3264dd269f969253ddd336925bad2ad0e0ab5cb6cf55b576f16d3b534cdebf1bad3274d927bf96925394db24b25aad2a5000ab4cb6cf77fd72e06d3b73ccdebf1bfdf666f92e9fdf925394d3249a5abd2a7018abcdb7df55b772ec6d3b534cdebf1bad326cd9669fb6b6d394d76496daaf2f5006ab4cb6cf5db572e06d3bd75edebf1bad3265db269f969253b4d32d925aad6a50015efffe003f82dfe01f06ffc035fc007f0ffc001e0ff01e0ff00ffc1e0000000fff5efffe007ff2dfe01f07fffc3dff007f8fffc01e0ffe1fcff00fff9e0004663fff5fffffc03f82dfe01f06ffc035fc807f0ffc001e0ff01e0ffc0ffc1fc003000fff5efffe003f86fff81f86ffc235fc40ff7ffc381e0ff01e3ff00ffc7e0818010fff5efffe003f82dfe41f06ffc035fc387f0ffc071e0ff19e0ff00ffc1e0000000fff7efffe3c3f82dfe21f06ffc037fc077f0ffc001f8ff01e0ff3cffc1e360000cfffdefffe033f8adfe11f7effc1f5fc007f0ffc00fe0ff07e0ff00ffc1e0180980fff5efffe00bf83dfe0ff06ffc035fc007f0ffc001e7ff01e0ff03ffc1e0060000fff5ec001ffb07ad01fe0f6c03ff583ff60f003ffe1f00fe1f00ff003e1f000000fff5efc01ffb07bfe1ffcf6c03ff7f3ff60f003fffdf00fe1ff0ffc03f1ffe0000fff5ec001ffb07ad01fe0f6f03ff583fffcfe03ffe1f00fe1f00ff203e1f018000fffdfc381ffb07ad01fe3f6c03ffd8fff60f003ffe1fc0ff1f08ff103eff007800fff5ec071ffb07ad19fe0f6c03ff583ff60f003ffe1f20fe1f00ff0e3e1f000000fff5ec001ffbc7ad01fe0ffcf3ff583ff63f1e3ffe1f10fe1f00ff01fe1f000780fff7ec00fffb07ed07fe0f6c03ff583ff60f01bffe3f08feff07ff003e1f00007cfff5ec001fff3fad01fe0f6c0fff583ff60f007ffe1f07fe1f00ff003e1f000003fff003fffff8ff80ffffff03fffc07fff1ff000000000000000000000000fffffffff003fffff8ffe0ffffffe3ffff07fffffffffffe000000000000000000fffffffff003fffff8ff9cffffff03fffc07fff1ff000001ff0000000000000000fffffffffc03ffffffff80ffffff03fffcc7fff1ff00000000fffe000000000000fffffffff003fffff8ff80ffffff03fffc07fff1ff000000000001ff0000000000fffffffff383fffff8ff80ffffff03fffc3ffff1ff00000000000000ffff000000fffffffff063fffff8ff83ffffff1ffffc07fff1ff000000000000000000fffe00fffffffff01ffffff8ff80ffffff03fffc07fff1ff0000000000000000000001fffffffffff000000000000000000000000000000000fffffffffffffffffffffffffffffffffffffffff8000000000000000000000000fffffffffffffffffffffffffffffffff000000007ff8000000000000000000000fffffffffffffffffffffffffffffffff000000000007ffffe0000000000000000fffffffffffffffffffffffffffffffff00000000000000001ff00000000000000fffffffffffffffffffffffffffffffff0000000000000000000fffffc00000000fffffffffffffffffffffffffffffffff0000000000000000000000003fffff000fffffffffffffffffffffffffffffffff000000000000000000000000000000ffffffffffffffffffffffffffffffffffff >>> (2112*j)) % 2^2112

def layer (j v : ℕ) : ℕ := (chunk j >>> (264*v)) % 2^264

def scale (n : ℕ) : ℕ := if n < 78 then 7 else min 7 ((n-78)/2)

def band (j n : ℕ) := layer j (scale n)

def bands (f : ℕ → ℕ) : ℕ :=
  band 0 (f 0) &&& band 1 (f 1) &&& band 2 (f 2) &&& band 3 (f 3) &&&
  band 4 (f 4) &&& band 5 (f 5) &&& band 6 (f 6) &&& band 7 (f 7)

def active (z : ℕ) : Bool := bands (fun j => pop (z ^^^ c j)) != 0

def usable (p : Atom × Atom) (t : ℕ) : Bool :=
  (t != 0) && pref p.1 p.2 t

def demand (p : Atom × Atom) (t q j : ℕ) : ℕ :=
  let d := c q ^^^ c j
  if d = 0 then w t
  else if d = p.1.z then w (p.1.t ^^^ t)
  else if d = p.2.z then w (p.2.t ^^^ t)
  else if d = (p.1.z ^^^ p.2.z) then w ((p.1.t ^^^ p.2.t) ^^^ t)
  else 0

lemma layer_subset : ∀ j ∈ range 8, ∀ v ∈ range 8,
    layer j 7 &&& layer j v = layer j 7 := by decide +kernel

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 50000 in
lemma existence : ∀ p ∈ bases, ∀ t ∈ L, usable p t = true →
    ∀ q ∈ range 8, bands (demand p t q) ≠ 0 := by decide +kernel

end RH.Hi
