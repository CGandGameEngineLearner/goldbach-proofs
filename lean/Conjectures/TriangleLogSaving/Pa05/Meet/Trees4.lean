import Conjectures.TriangleLogSaving.Pa05.Meet.TreePairsCore

/- SPDX-License-Identifier: Apache-2.0
   First peel the remaining three-point supports at a private coordinate.
   Then peel spanning forests inside the components arising from
   independent triangles and available two-point directions. -/
namespace CollisionSpan.PairForest

def order16 : List (ℕ × ℕ) := [(652,31),(653,32),(654,33),(655,34),(656,44),(657,48),(659,62),(660,64),(661,65),(663,74),(664,82),(665,83),(666,85),(667,88),(668,90),(669,91),(670,94),(671,95),(672,99),(673,100),(674,102),(675,138),(676,112),(677,148),(678,113),(679,114),(680,122),(681,128),(4941803158,163),(10971063958,73),(8292983442,147),(9897304722,123)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 95000000 in
lemma step16 : covered (16,32,32) := ⟨order16,by decide +kernel⟩

def order17 : List (ℕ × ℕ) := [(652,31),(653,32),(654,33),(655,34),(656,44),(657,48),(658,56),(659,62),(660,64),(661,65),(662,73),(663,74),(664,82),(665,83),(666,85),(667,88),(668,90),(669,91),(670,94),(671,95),(672,99),(673,100),(674,102),(675,138),(676,112),(677,148),(678,163),(679,114),(680,139),(681,128),(105,149),(98,113),(79,134),(38,122)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 95000000 in
lemma step17 : covered (17,38,34) := ⟨order17,by decide +kernel⟩

def order18 : List (ℕ × ℕ) := [(652,31),(653,32),(654,33),(655,34),(656,44),(657,48),(658,56),(659,62),(661,65),(662,73),(663,74),(664,82),(665,83),(666,85),(667,88),(668,90),(669,91),(670,94),(671,95),(673,100),(674,102),(675,138),(676,112),(677,148),(678,113),(679,114),(681,128),(8229891752,139),(6686379680,131),(9370725032,122),(8833830560,99),(7827161748,162),(10902110868,116)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 95000000 in
lemma step18 : covered (19,27,33) := ⟨order18,by decide +kernel⟩

def order19 : List (ℕ × ℕ) := [(652,31),(653,32),(654,33),(655,34),(656,44),(657,48),(658,56),(659,62),(660,64),(661,65),(662,73),(663,74),(664,82),(665,83),(666,85),(667,88),(668,90),(669,91),(670,94),(671,95),(672,99),(673,100),(674,102),(675,138),(676,112),(677,148),(678,113),(679,114),(680,122),(681,128),(183,162),(0,132)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 95000000 in
lemma step19 : covered (20,34,32) := ⟨order19,by decide +kernel⟩

end CollisionSpan.PairForest

/- SPDX-License-Identifier: Apache-2.0
   First peel the remaining three-point supports at a private coordinate.
   Then peel spanning forests inside the components arising from
   independent triangles and available two-point directions. -/
namespace CollisionSpan.PairForest

def order20 : List (ℕ × ℕ) := [(652,31),(653,32),(654,33),(656,44),(657,48),(658,56),(659,62),(660,64),(661,65),(662,73),(663,74),(664,82),(665,83),(666,85),(667,88),(668,90),(669,91),(670,94),(671,95),(672,99),(675,138),(676,112),(677,148),(678,113),(679,114),(680,122),(681,128),(6887969442,163),(6750868129,152),(10973452962,102),(10235253409,100),(8356137615,132),(8890911375,124)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 95000000 in
lemma step20 : covered (21,28,33) := ⟨order20,by decide +kernel⟩

def order21 : List (ℕ × ℕ) := [(652,31),(653,32),(654,33),(655,34),(656,44),(657,48),(658,56),(659,62),(660,64),(661,65),(662,73),(663,74),(664,82),(665,83),(666,85),(667,88),(668,90),(669,91),(670,94),(671,95),(672,99),(673,100),(674,102),(675,138),(676,112),(678,180),(677,113),(679,114),(680,122),(681,128),(154,148),(50,137),(16,132)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 95000000 in
lemma step21 : covered (29,35,33) := ⟨order21,by decide +kernel⟩

def order22 : List (ℕ × ℕ) := [(652,31),(653,32),(654,33),(655,34),(656,44),(657,48),(658,56),(659,62),(660,64),(661,65),(662,73),(663,74),(664,82),(665,83),(666,85),(667,88),(668,90),(669,91),(670,94),(671,95),(672,99),(673,100),(674,102),(675,138),(676,112),(677,148),(678,113),(679,114),(680,122),(681,128),(158,149),(143,134),(22,139)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 95000000 in
lemma step22 : covered (31,33,33) := ⟨order22,by decide +kernel⟩

def order23 : List (ℕ × ℕ) := [(652,31),(653,32),(654,33),(655,34),(656,44),(657,48),(658,56),(659,62),(660,64),(661,65),(662,73),(663,74),(664,82),(665,83),(666,85),(667,88),(668,90),(669,91),(670,94),(671,95),(672,99),(673,152),(674,102),(675,138),(676,112),(677,148),(678,113),(679,114),(680,139),(681,128),(141,145),(95,101)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 95000000 in
lemma step23 : covered (37,41,32) := ⟨order23,by decide +kernel⟩

end CollisionSpan.PairForest

/- SPDX-License-Identifier: Apache-2.0
   First peel the remaining three-point supports at a private coordinate.
   Then peel spanning forests inside the components arising from
   independent triangles and available two-point directions. -/
namespace CollisionSpan.PairForest

def order24 : List (ℕ × ℕ) := [(652,31),(653,32),(654,33),(655,34),(656,44),(657,48),(658,56),(659,62),(661,65),(662,123),(663,130),(664,82),(666,85),(667,88),(668,90),(669,91),(671,95),(672,99),(673,100),(674,102),(680,122),(681,128),(10986047142,180),(12122441382,163),(10977658533,148),(9773105828,161),(9300460195,150),(10842653348,145),(10102620835,138),(9035696807,164),(7685634718,134),(9022569118,114),(7757450905,152),(10230779545,115),(55,74),(54,147),(7827161748,162),(10902110868,116)]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 95000000 in
lemma step24 : covered (39,40,38) := ⟨order24,by decide +kernel⟩

end CollisionSpan.PairForest
