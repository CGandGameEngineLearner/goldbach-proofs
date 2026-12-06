module
public import FastNumeric
namespace ButheNumeric.SparseBlock1102
private theorem t423168_423169 : SumOk 7740716 129187 2782 2113 192 661 := Fast.checkedFast (by decide +kernel)
private theorem t423169_423170 : SumOk 7740716 129187 2782 2305 192 966 := Fast.checkedFast (by decide +kernel)
private theorem t423168_423170 : SumOk 7740716 129187 2782 2113 384 1627 := join (v:=7740716) (i:=129187) (s:=2782) (a:=2113) (n:=192) (m:=192) (z:=661) (w:=966) t423168_423169 t423169_423170
private theorem t423170_423171 : SumOk 7740716 129187 2782 2497 192 (-244) := Fast.checkedFast (by decide +kernel)
private theorem t423171_423172 : SumOk 7740716 129187 2782 2689 94 (-3228) := Fast.checkedFast (by decide +kernel)
private theorem t423170_423172 : SumOk 7740716 129187 2782 2497 286 (-3472) := join (v:=7740716) (i:=129187) (s:=2782) (a:=2497) (n:=192) (m:=94) (z:=(-244)) (w:=(-3228)) t423170_423171 t423171_423172
private theorem t423168_423172 : SumOk 7740716 129187 2782 2113 670 (-1845) := join (v:=7740716) (i:=129187) (s:=2782) (a:=2113) (n:=384) (m:=286) (z:=1627) (w:=(-3472)) t423168_423170 t423170_423172
public theorem p0 : SumOk 7740716 129187 2782 2113 670 (-1845) := t423168_423172
private theorem t423172_423173 : SumOk 7740357 129193 2782 1 192 (-106435) := Fast.checkedFast (by decide +kernel)
private theorem t423173_423174 : SumOk 7740357 129193 2782 193 192 112531 := Fast.checkedFast (by decide +kernel)
private theorem t423174_423175 : SumOk 7740357 129193 2782 385 192 73333 := Fast.checkedFast (by decide +kernel)
private theorem t423173_423175 : SumOk 7740357 129193 2782 193 384 185864 := join (v:=7740357) (i:=129193) (s:=2782) (a:=193) (n:=192) (m:=192) (z:=112531) (w:=73333) t423173_423174 t423174_423175
private theorem t423172_423175 : SumOk 7740357 129193 2782 1 576 79429 := join (v:=7740357) (i:=129193) (s:=2782) (a:=1) (n:=192) (m:=384) (z:=(-106435)) (w:=185864) t423172_423173 t423173_423175
private theorem t423175_423176 : SumOk 7740357 129193 2782 577 192 (-78010) := Fast.checkedFast (by decide +kernel)
private theorem t423176_423177 : SumOk 7740357 129193 2782 769 192 36394 := Fast.checkedFast (by decide +kernel)
private theorem t423175_423177 : SumOk 7740357 129193 2782 577 384 (-41616) := join (v:=7740357) (i:=129193) (s:=2782) (a:=577) (n:=192) (m:=192) (z:=(-78010)) (w:=36394) t423175_423176 t423176_423177
private theorem t423177_423178 : SumOk 7740357 129193 2782 961 192 (-51906) := Fast.checkedFast (by decide +kernel)
private theorem t423178_423179 : SumOk 7740357 129193 2782 1153 192 22941 := Fast.checkedFast (by decide +kernel)
private theorem t423177_423179 : SumOk 7740357 129193 2782 961 384 (-28965) := join (v:=7740357) (i:=129193) (s:=2782) (a:=961) (n:=192) (m:=192) (z:=(-51906)) (w:=22941) t423177_423178 t423178_423179
private theorem t423175_423179 : SumOk 7740357 129193 2782 577 768 (-70581) := join (v:=7740357) (i:=129193) (s:=2782) (a:=577) (n:=384) (m:=384) (z:=(-41616)) (w:=(-28965)) t423175_423177 t423177_423179
private theorem t423172_423179 : SumOk 7740357 129193 2782 1 1344 8848 := join (v:=7740357) (i:=129193) (s:=2782) (a:=1) (n:=576) (m:=768) (z:=79429) (w:=(-70581)) t423172_423175 t423175_423179
private theorem t423179_423180 : SumOk 7740357 129193 2782 1345 192 (-1001) := Fast.checkedFast (by decide +kernel)
private theorem t423180_423181 : SumOk 7740357 129193 2782 1537 192 (-13568) := Fast.checkedFast (by decide +kernel)
private theorem t423179_423181 : SumOk 7740357 129193 2782 1345 384 (-14569) := join (v:=7740357) (i:=129193) (s:=2782) (a:=1345) (n:=192) (m:=192) (z:=(-1001)) (w:=(-13568)) t423179_423180 t423180_423181
private theorem t423181_423182 : SumOk 7740357 129193 2782 1729 192 2193 := Fast.checkedFast (by decide +kernel)
private theorem t423182_423183 : SumOk 7740357 129193 2782 1921 192 5376 := Fast.checkedFast (by decide +kernel)
private theorem t423181_423183 : SumOk 7740357 129193 2782 1729 384 7569 := join (v:=7740357) (i:=129193) (s:=2782) (a:=1729) (n:=192) (m:=192) (z:=2193) (w:=5376) t423181_423182 t423182_423183
private theorem t423179_423183 : SumOk 7740357 129193 2782 1345 768 (-7000) := join (v:=7740357) (i:=129193) (s:=2782) (a:=1345) (n:=384) (m:=384) (z:=(-14569)) (w:=7569) t423179_423181 t423181_423183
private theorem t423183_423184 : SumOk 7740357 129193 2782 2113 192 661 := Fast.checkedFast (by decide +kernel)
private theorem t423184_423185 : SumOk 7740357 129193 2782 2305 192 971 := Fast.checkedFast (by decide +kernel)
private theorem t423183_423185 : SumOk 7740357 129193 2782 2113 384 1632 := join (v:=7740357) (i:=129193) (s:=2782) (a:=2113) (n:=192) (m:=192) (z:=661) (w:=971) t423183_423184 t423184_423185
private theorem t423185_423186 : SumOk 7740357 129193 2782 2497 192 (-255) := Fast.checkedFast (by decide +kernel)
private theorem t423186_423187 : SumOk 7740357 129193 2782 2689 94 (-3224) := Fast.checkedFast (by decide +kernel)
private theorem t423185_423187 : SumOk 7740357 129193 2782 2497 286 (-3479) := join (v:=7740357) (i:=129193) (s:=2782) (a:=2497) (n:=192) (m:=94) (z:=(-255)) (w:=(-3224)) t423185_423186 t423186_423187
private theorem t423183_423187 : SumOk 7740357 129193 2782 2113 670 (-1847) := join (v:=7740357) (i:=129193) (s:=2782) (a:=2113) (n:=384) (m:=286) (z:=1632) (w:=(-3479)) t423183_423185 t423185_423187
private theorem t423179_423187 : SumOk 7740357 129193 2782 1345 1438 (-8847) := join (v:=7740357) (i:=129193) (s:=2782) (a:=1345) (n:=768) (m:=670) (z:=(-7000)) (w:=(-1847)) t423179_423183 t423183_423187
private theorem t423172_423187 : SumOk 7740357 129193 2782 1 2782 1 := join (v:=7740357) (i:=129193) (s:=2782) (a:=1) (n:=1344) (m:=1438) (z:=8848) (w:=(-8847)) t423172_423179 t423179_423187
public theorem p1 : SumOk 7740357 129193 2782 1 2782 1 := t423172_423187
private theorem t423187_423188 : SumOk 7740117 129197 2782 1 192 (-106414) := Fast.checkedFast (by decide +kernel)
private theorem t423188_423189 : SumOk 7740117 129197 2782 193 192 112513 := Fast.checkedFast (by decide +kernel)
private theorem t423189_423190 : SumOk 7740117 129197 2782 385 192 73319 := Fast.checkedFast (by decide +kernel)
private theorem t423188_423190 : SumOk 7740117 129197 2782 193 384 185832 := join (v:=7740117) (i:=129197) (s:=2782) (a:=193) (n:=192) (m:=192) (z:=112513) (w:=73319) t423188_423189 t423189_423190
private theorem t423187_423190 : SumOk 7740117 129197 2782 1 576 79418 := join (v:=7740117) (i:=129197) (s:=2782) (a:=1) (n:=192) (m:=384) (z:=(-106414)) (w:=185832) t423187_423188 t423188_423190
private theorem t423190_423191 : SumOk 7740117 129197 2782 577 192 (-78006) := Fast.checkedFast (by decide +kernel)
private theorem t423191_423192 : SumOk 7740117 129197 2782 769 192 36405 := Fast.checkedFast (by decide +kernel)
private theorem t423190_423192 : SumOk 7740117 129197 2782 577 384 (-41601) := join (v:=7740117) (i:=129197) (s:=2782) (a:=577) (n:=192) (m:=192) (z:=(-78006)) (w:=36405) t423190_423191 t423191_423192
private theorem t423192_423193 : SumOk 7740117 129197 2782 961 192 (-51904) := Fast.checkedFast (by decide +kernel)
private theorem t423193_423194 : SumOk 7740117 129197 2782 1153 192 22950 := Fast.checkedFast (by decide +kernel)
private theorem t423192_423194 : SumOk 7740117 129197 2782 961 384 (-28954) := join (v:=7740117) (i:=129197) (s:=2782) (a:=961) (n:=192) (m:=192) (z:=(-51904)) (w:=22950) t423192_423193 t423193_423194
private theorem t423190_423194 : SumOk 7740117 129197 2782 577 768 (-70555) := join (v:=7740117) (i:=129197) (s:=2782) (a:=577) (n:=384) (m:=384) (z:=(-41601)) (w:=(-28954)) t423190_423192 t423192_423194
private theorem t423187_423194 : SumOk 7740117 129197 2782 1 1344 8863 := join (v:=7740117) (i:=129197) (s:=2782) (a:=1) (n:=576) (m:=768) (z:=79418) (w:=(-70555)) t423187_423190 t423190_423194
private theorem t423194_423195 : SumOk 7740117 129197 2782 1345 192 (-1000) := Fast.checkedFast (by decide +kernel)
private theorem t423195_423196 : SumOk 7740117 129197 2782 1537 192 (-13574) := Fast.checkedFast (by decide +kernel)
private theorem t423194_423196 : SumOk 7740117 129197 2782 1345 384 (-14574) := join (v:=7740117) (i:=129197) (s:=2782) (a:=1345) (n:=192) (m:=192) (z:=(-1000)) (w:=(-13574)) t423194_423195 t423195_423196
private theorem t423196_423197 : SumOk 7740117 129197 2782 1729 192 2192 := Fast.checkedFast (by decide +kernel)
private theorem t423197_423198 : SumOk 7740117 129197 2782 1921 192 5375 := Fast.checkedFast (by decide +kernel)
private theorem t423196_423198 : SumOk 7740117 129197 2782 1729 384 7567 := join (v:=7740117) (i:=129197) (s:=2782) (a:=1729) (n:=192) (m:=192) (z:=2192) (w:=5375) t423196_423197 t423197_423198
private theorem t423194_423198 : SumOk 7740117 129197 2782 1345 768 (-7007) := join (v:=7740117) (i:=129197) (s:=2782) (a:=1345) (n:=384) (m:=384) (z:=(-14574)) (w:=7567) t423194_423196 t423196_423198
private theorem t423198_423199 : SumOk 7740117 129197 2782 2113 192 663 := Fast.checkedFast (by decide +kernel)
private theorem t423199_423200 : SumOk 7740117 129197 2782 2305 192 968 := Fast.checkedFast (by decide +kernel)
private theorem t423198_423200 : SumOk 7740117 129197 2782 2113 384 1631 := join (v:=7740117) (i:=129197) (s:=2782) (a:=2113) (n:=192) (m:=192) (z:=663) (w:=968) t423198_423199 t423199_423200
private theorem t423200_423201 : SumOk 7740117 129197 2782 2497 192 (-265) := Fast.checkedFast (by decide +kernel)
private theorem t423201_423202 : SumOk 7740117 129197 2782 2689 94 (-3221) := Fast.checkedFast (by decide +kernel)
private theorem t423200_423202 : SumOk 7740117 129197 2782 2497 286 (-3486) := join (v:=7740117) (i:=129197) (s:=2782) (a:=2497) (n:=192) (m:=94) (z:=(-265)) (w:=(-3221)) t423200_423201 t423201_423202
private theorem t423198_423202 : SumOk 7740117 129197 2782 2113 670 (-1855) := join (v:=7740117) (i:=129197) (s:=2782) (a:=2113) (n:=384) (m:=286) (z:=1631) (w:=(-3486)) t423198_423200 t423200_423202
private theorem t423194_423202 : SumOk 7740117 129197 2782 1345 1438 (-8862) := join (v:=7740117) (i:=129197) (s:=2782) (a:=1345) (n:=768) (m:=670) (z:=(-7007)) (w:=(-1855)) t423194_423198 t423198_423202
private theorem t423187_423202 : SumOk 7740117 129197 2782 1 2782 1 := join (v:=7740117) (i:=129197) (s:=2782) (a:=1) (n:=1344) (m:=1438) (z:=8863) (w:=(-8862)) t423187_423194 t423194_423202
public theorem p2 : SumOk 7740117 129197 2782 1 2782 1 := t423187_423202
private theorem t423202_423203 : SumOk 7739398 129209 2781 1 192 (-106409) := Fast.checkedFast (by decide +kernel)
private theorem t423203_423204 : SumOk 7739398 129209 2781 193 192 112519 := Fast.checkedFast (by decide +kernel)
private theorem t423204_423205 : SumOk 7739398 129209 2781 385 192 73309 := Fast.checkedFast (by decide +kernel)
private theorem t423203_423205 : SumOk 7739398 129209 2781 193 384 185828 := join (v:=7739398) (i:=129209) (s:=2781) (a:=193) (n:=192) (m:=192) (z:=112519) (w:=73309) t423203_423204 t423204_423205
private theorem t423202_423205 : SumOk 7739398 129209 2781 1 576 79419 := join (v:=7739398) (i:=129209) (s:=2781) (a:=1) (n:=192) (m:=384) (z:=(-106409)) (w:=185828) t423202_423203 t423203_423205
private theorem t423205_423206 : SumOk 7739398 129209 2781 577 192 (-78010) := Fast.checkedFast (by decide +kernel)
private theorem t423206_423207 : SumOk 7739398 129209 2781 769 192 36415 := Fast.checkedFast (by decide +kernel)
private theorem t423205_423207 : SumOk 7739398 129209 2781 577 384 (-41595) := join (v:=7739398) (i:=129209) (s:=2781) (a:=577) (n:=192) (m:=192) (z:=(-78010)) (w:=36415) t423205_423206 t423206_423207
private theorem t423207_423208 : SumOk 7739398 129209 2781 961 192 (-51914) := Fast.checkedFast (by decide +kernel)
private theorem t423208_423209 : SumOk 7739398 129209 2781 1153 192 22936 := Fast.checkedFast (by decide +kernel)
private theorem t423207_423209 : SumOk 7739398 129209 2781 961 384 (-28978) := join (v:=7739398) (i:=129209) (s:=2781) (a:=961) (n:=192) (m:=192) (z:=(-51914)) (w:=22936) t423207_423208 t423208_423209
private theorem t423205_423209 : SumOk 7739398 129209 2781 577 768 (-70573) := join (v:=7739398) (i:=129209) (s:=2781) (a:=577) (n:=384) (m:=384) (z:=(-41595)) (w:=(-28978)) t423205_423207 t423207_423209
private theorem t423202_423209 : SumOk 7739398 129209 2781 1 1344 8846 := join (v:=7739398) (i:=129209) (s:=2781) (a:=1) (n:=576) (m:=768) (z:=79419) (w:=(-70573)) t423202_423205 t423205_423209
private theorem t423209_423210 : SumOk 7739398 129209 2781 1345 192 (-1010) := Fast.checkedFast (by decide +kernel)
private theorem t423210_423211 : SumOk 7739398 129209 2781 1537 192 (-13578) := Fast.checkedFast (by decide +kernel)
private theorem t423209_423211 : SumOk 7739398 129209 2781 1345 384 (-14588) := join (v:=7739398) (i:=129209) (s:=2781) (a:=1345) (n:=192) (m:=192) (z:=(-1010)) (w:=(-13578)) t423209_423210 t423210_423211
private theorem t423211_423212 : SumOk 7739398 129209 2781 1729 192 2182 := Fast.checkedFast (by decide +kernel)
private theorem t423212_423213 : SumOk 7739398 129209 2781 1921 192 5383 := Fast.checkedFast (by decide +kernel)
private theorem t423211_423213 : SumOk 7739398 129209 2781 1729 384 7565 := join (v:=7739398) (i:=129209) (s:=2781) (a:=1729) (n:=192) (m:=192) (z:=2182) (w:=5383) t423211_423212 t423212_423213
private theorem t423209_423213 : SumOk 7739398 129209 2781 1345 768 (-7023) := join (v:=7739398) (i:=129209) (s:=2781) (a:=1345) (n:=384) (m:=384) (z:=(-14588)) (w:=7565) t423209_423211 t423211_423213
private theorem t423213_423214 : SumOk 7739398 129209 2781 2113 192 680 := Fast.checkedFast (by decide +kernel)
private theorem t423214_423215 : SumOk 7739398 129209 2781 2305 192 966 := Fast.checkedFast (by decide +kernel)
private theorem t423213_423215 : SumOk 7739398 129209 2781 2113 384 1646 := join (v:=7739398) (i:=129209) (s:=2781) (a:=2113) (n:=192) (m:=192) (z:=680) (w:=966) t423213_423214 t423214_423215
private theorem t423215_423216 : SumOk 7739398 129209 2781 2497 192 (-253) := Fast.checkedFast (by decide +kernel)
private theorem t423216_423217 : SumOk 7739398 129209 2781 2689 93 (-3215) := Fast.checkedFast (by decide +kernel)
private theorem t423215_423217 : SumOk 7739398 129209 2781 2497 285 (-3468) := join (v:=7739398) (i:=129209) (s:=2781) (a:=2497) (n:=192) (m:=93) (z:=(-253)) (w:=(-3215)) t423215_423216 t423216_423217
private theorem t423213_423217 : SumOk 7739398 129209 2781 2113 669 (-1822) := join (v:=7739398) (i:=129209) (s:=2781) (a:=2113) (n:=384) (m:=285) (z:=1646) (w:=(-3468)) t423213_423215 t423215_423217
private theorem t423209_423217 : SumOk 7739398 129209 2781 1345 1437 (-8845) := join (v:=7739398) (i:=129209) (s:=2781) (a:=1345) (n:=768) (m:=669) (z:=(-7023)) (w:=(-1822)) t423209_423213 t423213_423217
private theorem t423202_423217 : SumOk 7739398 129209 2781 1 2781 1 := join (v:=7739398) (i:=129209) (s:=2781) (a:=1) (n:=1344) (m:=1437) (z:=8846) (w:=(-8845)) t423202_423209 t423209_423217
public theorem p3 : SumOk 7739398 129209 2781 1 2781 1 := t423202_423217
private theorem t423217_423218 : SumOk 7738680 129221 2781 1 192 (-106409) := Fast.checkedFast (by decide +kernel)
private theorem t423218_423219 : SumOk 7738680 129221 2781 193 192 112525 := Fast.checkedFast (by decide +kernel)
private theorem t423219_423220 : SumOk 7738680 129221 2781 385 192 73292 := Fast.checkedFast (by decide +kernel)
private theorem t423218_423220 : SumOk 7738680 129221 2781 193 384 185817 := join (v:=7738680) (i:=129221) (s:=2781) (a:=193) (n:=192) (m:=192) (z:=112525) (w:=73292) t423218_423219 t423219_423220
private theorem t423217_423220 : SumOk 7738680 129221 2781 1 576 79408 := join (v:=7738680) (i:=129221) (s:=2781) (a:=1) (n:=192) (m:=384) (z:=(-106409)) (w:=185817) t423217_423218 t423218_423220
private theorem t423220_423221 : SumOk 7738680 129221 2781 577 192 (-77999) := Fast.checkedFast (by decide +kernel)
private theorem t423221_423222 : SumOk 7738680 129221 2781 769 192 36400 := Fast.checkedFast (by decide +kernel)
private theorem t423220_423222 : SumOk 7738680 129221 2781 577 384 (-41599) := join (v:=7738680) (i:=129221) (s:=2781) (a:=577) (n:=192) (m:=192) (z:=(-77999)) (w:=36400) t423220_423221 t423221_423222
private theorem t423222_423223 : SumOk 7738680 129221 2781 961 192 (-51912) := Fast.checkedFast (by decide +kernel)
private theorem t423223_423224 : SumOk 7738680 129221 2781 1153 192 22944 := Fast.checkedFast (by decide +kernel)
private theorem t423222_423224 : SumOk 7738680 129221 2781 961 384 (-28968) := join (v:=7738680) (i:=129221) (s:=2781) (a:=961) (n:=192) (m:=192) (z:=(-51912)) (w:=22944) t423222_423223 t423223_423224
private theorem t423220_423224 : SumOk 7738680 129221 2781 577 768 (-70567) := join (v:=7738680) (i:=129221) (s:=2781) (a:=577) (n:=384) (m:=384) (z:=(-41599)) (w:=(-28968)) t423220_423222 t423222_423224
private theorem t423217_423224 : SumOk 7738680 129221 2781 1 1344 8841 := join (v:=7738680) (i:=129221) (s:=2781) (a:=1) (n:=576) (m:=768) (z:=79408) (w:=(-70567)) t423217_423220 t423220_423224
private theorem t423224_423225 : SumOk 7738680 129221 2781 1345 192 (-1013) := Fast.checkedFast (by decide +kernel)
private theorem t423225_423226 : SumOk 7738680 129221 2781 1537 192 (-13565) := Fast.checkedFast (by decide +kernel)
private theorem t423224_423226 : SumOk 7738680 129221 2781 1345 384 (-14578) := join (v:=7738680) (i:=129221) (s:=2781) (a:=1345) (n:=192) (m:=192) (z:=(-1013)) (w:=(-13565)) t423224_423225 t423225_423226
private theorem t423226_423227 : SumOk 7738680 129221 2781 1729 192 2185 := Fast.checkedFast (by decide +kernel)
private theorem t423227_423228 : SumOk 7738680 129221 2781 1921 192 5378 := Fast.checkedFast (by decide +kernel)
private theorem t423226_423228 : SumOk 7738680 129221 2781 1729 384 7563 := join (v:=7738680) (i:=129221) (s:=2781) (a:=1729) (n:=192) (m:=192) (z:=2185) (w:=5378) t423226_423227 t423227_423228
private theorem t423224_423228 : SumOk 7738680 129221 2781 1345 768 (-7015) := join (v:=7738680) (i:=129221) (s:=2781) (a:=1345) (n:=384) (m:=384) (z:=(-14578)) (w:=7563) t423224_423226 t423226_423228
private theorem t423228_423229 : SumOk 7738680 129221 2781 2113 192 680 := Fast.checkedFast (by decide +kernel)
private theorem t423229_423230 : SumOk 7738680 129221 2781 2305 192 960 := Fast.checkedFast (by decide +kernel)
private theorem t423228_423230 : SumOk 7738680 129221 2781 2113 384 1640 := join (v:=7738680) (i:=129221) (s:=2781) (a:=2113) (n:=192) (m:=192) (z:=680) (w:=960) t423228_423229 t423229_423230
private theorem t423230_423231 : SumOk 7738680 129221 2781 2497 192 (-257) := Fast.checkedFast (by decide +kernel)
private theorem t423231_423232 : SumOk 7738680 129221 2781 2689 93 (-3208) := Fast.checkedFast (by decide +kernel)
private theorem t423230_423232 : SumOk 7738680 129221 2781 2497 285 (-3465) := join (v:=7738680) (i:=129221) (s:=2781) (a:=2497) (n:=192) (m:=93) (z:=(-257)) (w:=(-3208)) t423230_423231 t423231_423232
private theorem t423228_423232 : SumOk 7738680 129221 2781 2113 669 (-1825) := join (v:=7738680) (i:=129221) (s:=2781) (a:=2113) (n:=384) (m:=285) (z:=1640) (w:=(-3465)) t423228_423230 t423230_423232
private theorem t423224_423232 : SumOk 7738680 129221 2781 1345 1437 (-8840) := join (v:=7738680) (i:=129221) (s:=2781) (a:=1345) (n:=768) (m:=669) (z:=(-7015)) (w:=(-1825)) t423224_423228 t423228_423232
private theorem t423217_423232 : SumOk 7738680 129221 2781 1 2781 1 := join (v:=7738680) (i:=129221) (s:=2781) (a:=1) (n:=1344) (m:=1437) (z:=8841) (w:=(-8840)) t423217_423224 t423224_423232
public theorem p4 : SumOk 7738680 129221 2781 1 2781 1 := t423217_423232
private theorem t423232_423233 : SumOk 7738560 129223 2781 1 192 (-106415) := Fast.checkedFast (by decide +kernel)
private theorem t423233_423234 : SumOk 7738560 129223 2781 193 192 112530 := Fast.checkedFast (by decide +kernel)
private theorem t423234_423235 : SumOk 7738560 129223 2781 385 192 73298 := Fast.checkedFast (by decide +kernel)
private theorem t423233_423235 : SumOk 7738560 129223 2781 193 384 185828 := join (v:=7738560) (i:=129223) (s:=2781) (a:=193) (n:=192) (m:=192) (z:=112530) (w:=73298) t423233_423234 t423234_423235
private theorem t423232_423235 : SumOk 7738560 129223 2781 1 576 79413 := join (v:=7738560) (i:=129223) (s:=2781) (a:=1) (n:=192) (m:=384) (z:=(-106415)) (w:=185828) t423232_423233 t423233_423235
private theorem t423235_423236 : SumOk 7738560 129223 2781 577 192 (-77992) := Fast.checkedFast (by decide +kernel)
private theorem t423236_423237 : SumOk 7738560 129223 2781 769 192 36398 := Fast.checkedFast (by decide +kernel)
private theorem t423235_423237 : SumOk 7738560 129223 2781 577 384 (-41594) := join (v:=7738560) (i:=129223) (s:=2781) (a:=577) (n:=192) (m:=192) (z:=(-77992)) (w:=36398) t423235_423236 t423236_423237
private theorem t423237_423238 : SumOk 7738560 129223 2781 961 192 (-51906) := Fast.checkedFast (by decide +kernel)
private theorem t423238_423239 : SumOk 7738560 129223 2781 1153 192 22942 := Fast.checkedFast (by decide +kernel)
private theorem t423237_423239 : SumOk 7738560 129223 2781 961 384 (-28964) := join (v:=7738560) (i:=129223) (s:=2781) (a:=961) (n:=192) (m:=192) (z:=(-51906)) (w:=22942) t423237_423238 t423238_423239
private theorem t423235_423239 : SumOk 7738560 129223 2781 577 768 (-70558) := join (v:=7738560) (i:=129223) (s:=2781) (a:=577) (n:=384) (m:=384) (z:=(-41594)) (w:=(-28964)) t423235_423237 t423237_423239
private theorem t423232_423239 : SumOk 7738560 129223 2781 1 1344 8855 := join (v:=7738560) (i:=129223) (s:=2781) (a:=1) (n:=576) (m:=768) (z:=79413) (w:=(-70558)) t423232_423235 t423235_423239
private theorem t423239_423240 : SumOk 7738560 129223 2781 1345 192 (-1010) := Fast.checkedFast (by decide +kernel)
private theorem t423240_423241 : SumOk 7738560 129223 2781 1537 192 (-13567) := Fast.checkedFast (by decide +kernel)
private theorem t423239_423241 : SumOk 7738560 129223 2781 1345 384 (-14577) := join (v:=7738560) (i:=129223) (s:=2781) (a:=1345) (n:=192) (m:=192) (z:=(-1010)) (w:=(-13567)) t423239_423240 t423240_423241
private theorem t423241_423242 : SumOk 7738560 129223 2781 1729 192 2182 := Fast.checkedFast (by decide +kernel)
private theorem t423242_423243 : SumOk 7738560 129223 2781 1921 192 5379 := Fast.checkedFast (by decide +kernel)
private theorem t423241_423243 : SumOk 7738560 129223 2781 1729 384 7561 := join (v:=7738560) (i:=129223) (s:=2781) (a:=1729) (n:=192) (m:=192) (z:=2182) (w:=5379) t423241_423242 t423242_423243
private theorem t423239_423243 : SumOk 7738560 129223 2781 1345 768 (-7016) := join (v:=7738560) (i:=129223) (s:=2781) (a:=1345) (n:=384) (m:=384) (z:=(-14577)) (w:=7561) t423239_423241 t423241_423243
private theorem t423243_423244 : SumOk 7738560 129223 2781 2113 192 676 := Fast.checkedFast (by decide +kernel)
private theorem t423244_423245 : SumOk 7738560 129223 2781 2305 192 959 := Fast.checkedFast (by decide +kernel)
private theorem t423243_423245 : SumOk 7738560 129223 2781 2113 384 1635 := join (v:=7738560) (i:=129223) (s:=2781) (a:=2113) (n:=192) (m:=192) (z:=676) (w:=959) t423243_423244 t423244_423245
private theorem t423245_423246 : SumOk 7738560 129223 2781 2497 192 (-265) := Fast.checkedFast (by decide +kernel)
private theorem t423246_423247 : SumOk 7738560 129223 2781 2689 93 (-3208) := Fast.checkedFast (by decide +kernel)
private theorem t423245_423247 : SumOk 7738560 129223 2781 2497 285 (-3473) := join (v:=7738560) (i:=129223) (s:=2781) (a:=2497) (n:=192) (m:=93) (z:=(-265)) (w:=(-3208)) t423245_423246 t423246_423247
private theorem t423243_423247 : SumOk 7738560 129223 2781 2113 669 (-1838) := join (v:=7738560) (i:=129223) (s:=2781) (a:=2113) (n:=384) (m:=285) (z:=1635) (w:=(-3473)) t423243_423245 t423245_423247
private theorem t423239_423247 : SumOk 7738560 129223 2781 1345 1437 (-8854) := join (v:=7738560) (i:=129223) (s:=2781) (a:=1345) (n:=768) (m:=669) (z:=(-7016)) (w:=(-1838)) t423239_423243 t423243_423247
private theorem t423232_423247 : SumOk 7738560 129223 2781 1 2781 1 := join (v:=7738560) (i:=129223) (s:=2781) (a:=1) (n:=1344) (m:=1437) (z:=8855) (w:=(-8854)) t423232_423239 t423239_423247
public theorem p5 : SumOk 7738560 129223 2781 1 2781 1 := t423232_423247
private theorem t423247_423248 : SumOk 7738201 129229 2781 1 192 (-106403) := Fast.checkedFast (by decide +kernel)
private theorem t423248_423249 : SumOk 7738201 129229 2781 193 192 112528 := Fast.checkedFast (by decide +kernel)
private theorem t423249_423250 : SumOk 7738201 129229 2781 385 192 73297 := Fast.checkedFast (by decide +kernel)
private theorem t423248_423250 : SumOk 7738201 129229 2781 193 384 185825 := join (v:=7738201) (i:=129229) (s:=2781) (a:=193) (n:=192) (m:=192) (z:=112528) (w:=73297) t423248_423249 t423249_423250
private theorem t423247_423250 : SumOk 7738201 129229 2781 1 576 79422 := join (v:=7738201) (i:=129229) (s:=2781) (a:=1) (n:=192) (m:=384) (z:=(-106403)) (w:=185825) t423247_423248 t423248_423250
private theorem t423250_423251 : SumOk 7738201 129229 2781 577 192 (-77994) := Fast.checkedFast (by decide +kernel)
private theorem t423251_423252 : SumOk 7738201 129229 2781 769 192 36399 := Fast.checkedFast (by decide +kernel)
private theorem t423250_423252 : SumOk 7738201 129229 2781 577 384 (-41595) := join (v:=7738201) (i:=129229) (s:=2781) (a:=577) (n:=192) (m:=192) (z:=(-77994)) (w:=36399) t423250_423251 t423251_423252
private theorem t423252_423253 : SumOk 7738201 129229 2781 961 192 (-51902) := Fast.checkedFast (by decide +kernel)
private theorem t423253_423254 : SumOk 7738201 129229 2781 1153 192 22939 := Fast.checkedFast (by decide +kernel)
private theorem t423252_423254 : SumOk 7738201 129229 2781 961 384 (-28963) := join (v:=7738201) (i:=129229) (s:=2781) (a:=961) (n:=192) (m:=192) (z:=(-51902)) (w:=22939) t423252_423253 t423253_423254
private theorem t423250_423254 : SumOk 7738201 129229 2781 577 768 (-70558) := join (v:=7738201) (i:=129229) (s:=2781) (a:=577) (n:=384) (m:=384) (z:=(-41595)) (w:=(-28963)) t423250_423252 t423252_423254
private theorem t423247_423254 : SumOk 7738201 129229 2781 1 1344 8864 := join (v:=7738201) (i:=129229) (s:=2781) (a:=1) (n:=576) (m:=768) (z:=79422) (w:=(-70558)) t423247_423250 t423250_423254
private theorem t423254_423255 : SumOk 7738201 129229 2781 1345 192 (-1000) := Fast.checkedFast (by decide +kernel)
private theorem t423255_423256 : SumOk 7738201 129229 2781 1537 192 (-13580) := Fast.checkedFast (by decide +kernel)
private theorem t423254_423256 : SumOk 7738201 129229 2781 1345 384 (-14580) := join (v:=7738201) (i:=129229) (s:=2781) (a:=1345) (n:=192) (m:=192) (z:=(-1000)) (w:=(-13580)) t423254_423255 t423255_423256
private theorem t423256_423257 : SumOk 7738201 129229 2781 1729 192 2178 := Fast.checkedFast (by decide +kernel)
private theorem t423257_423258 : SumOk 7738201 129229 2781 1921 192 5373 := Fast.checkedFast (by decide +kernel)
private theorem t423256_423258 : SumOk 7738201 129229 2781 1729 384 7551 := join (v:=7738201) (i:=129229) (s:=2781) (a:=1729) (n:=192) (m:=192) (z:=2178) (w:=5373) t423256_423257 t423257_423258
private theorem t423254_423258 : SumOk 7738201 129229 2781 1345 768 (-7029) := join (v:=7738201) (i:=129229) (s:=2781) (a:=1345) (n:=384) (m:=384) (z:=(-14580)) (w:=7551) t423254_423256 t423256_423258
private theorem t423258_423259 : SumOk 7738201 129229 2781 2113 192 680 := Fast.checkedFast (by decide +kernel)
private theorem t423259_423260 : SumOk 7738201 129229 2781 2305 192 961 := Fast.checkedFast (by decide +kernel)
private theorem t423258_423260 : SumOk 7738201 129229 2781 2113 384 1641 := join (v:=7738201) (i:=129229) (s:=2781) (a:=2113) (n:=192) (m:=192) (z:=680) (w:=961) t423258_423259 t423259_423260
private theorem t423260_423261 : SumOk 7738201 129229 2781 2497 192 (-262) := Fast.checkedFast (by decide +kernel)
private theorem t423261_423262 : SumOk 7738201 129229 2781 2689 93 (-3213) := Fast.checkedFast (by decide +kernel)
private theorem t423260_423262 : SumOk 7738201 129229 2781 2497 285 (-3475) := join (v:=7738201) (i:=129229) (s:=2781) (a:=2497) (n:=192) (m:=93) (z:=(-262)) (w:=(-3213)) t423260_423261 t423261_423262
private theorem t423258_423262 : SumOk 7738201 129229 2781 2113 669 (-1834) := join (v:=7738201) (i:=129229) (s:=2781) (a:=2113) (n:=384) (m:=285) (z:=1641) (w:=(-3475)) t423258_423260 t423260_423262
private theorem t423254_423262 : SumOk 7738201 129229 2781 1345 1437 (-8863) := join (v:=7738201) (i:=129229) (s:=2781) (a:=1345) (n:=768) (m:=669) (z:=(-7029)) (w:=(-1834)) t423254_423258 t423258_423262
private theorem t423247_423262 : SumOk 7738201 129229 2781 1 2781 1 := join (v:=7738201) (i:=129229) (s:=2781) (a:=1) (n:=1344) (m:=1437) (z:=8864) (w:=(-8863)) t423247_423254 t423254_423262
public theorem p6 : SumOk 7738201 129229 2781 1 2781 1 := t423247_423262
private theorem t423262_423263 : SumOk 7736165 129263 2781 1 192 (-106403) := Fast.checkedFast (by decide +kernel)
private theorem t423263_423264 : SumOk 7736165 129263 2781 193 192 112501 := Fast.checkedFast (by decide +kernel)
private theorem t423264_423265 : SumOk 7736165 129263 2781 385 192 73288 := Fast.checkedFast (by decide +kernel)
private theorem t423263_423265 : SumOk 7736165 129263 2781 193 384 185789 := join (v:=7736165) (i:=129263) (s:=2781) (a:=193) (n:=192) (m:=192) (z:=112501) (w:=73288) t423263_423264 t423264_423265
private theorem t423262_423265 : SumOk 7736165 129263 2781 1 576 79386 := join (v:=7736165) (i:=129263) (s:=2781) (a:=1) (n:=192) (m:=384) (z:=(-106403)) (w:=185789) t423262_423263 t423263_423265
private theorem t423265_423266 : SumOk 7736165 129263 2781 577 192 (-77980) := Fast.checkedFast (by decide +kernel)
private theorem t423266_423267 : SumOk 7736165 129263 2781 769 192 36380 := Fast.checkedFast (by decide +kernel)
private theorem t423265_423267 : SumOk 7736165 129263 2781 577 384 (-41600) := join (v:=7736165) (i:=129263) (s:=2781) (a:=577) (n:=192) (m:=192) (z:=(-77980)) (w:=36380) t423265_423266 t423266_423267
private theorem t423267_423268 : SumOk 7736165 129263 2781 961 192 (-51911) := Fast.checkedFast (by decide +kernel)
private theorem t423268_423269 : SumOk 7736165 129263 2781 1153 192 22955 := Fast.checkedFast (by decide +kernel)
private theorem t423267_423269 : SumOk 7736165 129263 2781 961 384 (-28956) := join (v:=7736165) (i:=129263) (s:=2781) (a:=961) (n:=192) (m:=192) (z:=(-51911)) (w:=22955) t423267_423268 t423268_423269
private theorem t423265_423269 : SumOk 7736165 129263 2781 577 768 (-70556) := join (v:=7736165) (i:=129263) (s:=2781) (a:=577) (n:=384) (m:=384) (z:=(-41600)) (w:=(-28956)) t423265_423267 t423267_423269
private theorem t423262_423269 : SumOk 7736165 129263 2781 1 1344 8830 := join (v:=7736165) (i:=129263) (s:=2781) (a:=1) (n:=576) (m:=768) (z:=79386) (w:=(-70556)) t423262_423265 t423265_423269
private theorem t423269_423270 : SumOk 7736165 129263 2781 1345 192 (-1005) := Fast.checkedFast (by decide +kernel)
private theorem t423270_423271 : SumOk 7736165 129263 2781 1537 192 (-13565) := Fast.checkedFast (by decide +kernel)
private theorem t423269_423271 : SumOk 7736165 129263 2781 1345 384 (-14570) := join (v:=7736165) (i:=129263) (s:=2781) (a:=1345) (n:=192) (m:=192) (z:=(-1005)) (w:=(-13565)) t423269_423270 t423270_423271
private theorem t423271_423272 : SumOk 7736165 129263 2781 1729 192 2178 := Fast.checkedFast (by decide +kernel)
private theorem t423272_423273 : SumOk 7736165 129263 2781 1921 192 5383 := Fast.checkedFast (by decide +kernel)
private theorem t423271_423273 : SumOk 7736165 129263 2781 1729 384 7561 := join (v:=7736165) (i:=129263) (s:=2781) (a:=1729) (n:=192) (m:=192) (z:=2178) (w:=5383) t423271_423272 t423272_423273
private theorem t423269_423273 : SumOk 7736165 129263 2781 1345 768 (-7009) := join (v:=7736165) (i:=129263) (s:=2781) (a:=1345) (n:=384) (m:=384) (z:=(-14570)) (w:=7561) t423269_423271 t423271_423273
private theorem t423273_423274 : SumOk 7736165 129263 2781 2113 192 696 := Fast.checkedFast (by decide +kernel)
private theorem t423274_423275 : SumOk 7736165 129263 2781 2305 192 950 := Fast.checkedFast (by decide +kernel)
private theorem t423273_423275 : SumOk 7736165 129263 2781 2113 384 1646 := join (v:=7736165) (i:=129263) (s:=2781) (a:=2113) (n:=192) (m:=192) (z:=696) (w:=950) t423273_423274 t423274_423275
private theorem t423275_423276 : SumOk 7736165 129263 2781 2497 192 (-279) := Fast.checkedFast (by decide +kernel)
private theorem t423276_423277 : SumOk 7736165 129263 2781 2689 93 (-3187) := Fast.checkedFast (by decide +kernel)
private theorem t423275_423277 : SumOk 7736165 129263 2781 2497 285 (-3466) := join (v:=7736165) (i:=129263) (s:=2781) (a:=2497) (n:=192) (m:=93) (z:=(-279)) (w:=(-3187)) t423275_423276 t423276_423277
private theorem t423273_423277 : SumOk 7736165 129263 2781 2113 669 (-1820) := join (v:=7736165) (i:=129263) (s:=2781) (a:=2113) (n:=384) (m:=285) (z:=1646) (w:=(-3466)) t423273_423275 t423275_423277
private theorem t423269_423277 : SumOk 7736165 129263 2781 1345 1437 (-8829) := join (v:=7736165) (i:=129263) (s:=2781) (a:=1345) (n:=768) (m:=669) (z:=(-7009)) (w:=(-1820)) t423269_423273 t423273_423277
private theorem t423262_423277 : SumOk 7736165 129263 2781 1 2781 1 := join (v:=7736165) (i:=129263) (s:=2781) (a:=1) (n:=1344) (m:=1437) (z:=8830) (w:=(-8829)) t423262_423269 t423269_423277
public theorem p7 : SumOk 7736165 129263 2781 1 2781 1 := t423262_423277
private theorem t423277_423278 : SumOk 7735328 129277 2781 1 192 (-106370) := Fast.checkedFast (by decide +kernel)
private theorem t423278_423279 : SumOk 7735328 129277 2781 193 192 112508 := Fast.checkedFast (by decide +kernel)
private theorem t423279_423280 : SumOk 7735328 129277 2781 385 192 73240 := Fast.checkedFast (by decide +kernel)
private theorem t423278_423280 : SumOk 7735328 129277 2781 193 384 185748 := join (v:=7735328) (i:=129277) (s:=2781) (a:=193) (n:=192) (m:=192) (z:=112508) (w:=73240) t423278_423279 t423279_423280
private theorem t423277_423280 : SumOk 7735328 129277 2781 1 576 79378 := join (v:=7735328) (i:=129277) (s:=2781) (a:=1) (n:=192) (m:=384) (z:=(-106370)) (w:=185748) t423277_423278 t423278_423280
private theorem t423280_423281 : SumOk 7735328 129277 2781 577 192 (-77970) := Fast.checkedFast (by decide +kernel)
private theorem t423281_423282 : SumOk 7735328 129277 2781 769 192 36379 := Fast.checkedFast (by decide +kernel)
private theorem t423280_423282 : SumOk 7735328 129277 2781 577 384 (-41591) := join (v:=7735328) (i:=129277) (s:=2781) (a:=577) (n:=192) (m:=192) (z:=(-77970)) (w:=36379) t423280_423281 t423281_423282
private theorem t423282_423283 : SumOk 7735328 129277 2781 961 192 (-51909) := Fast.checkedFast (by decide +kernel)
private theorem t423283_423284 : SumOk 7735328 129277 2781 1153 192 22935 := Fast.checkedFast (by decide +kernel)
private theorem t423282_423284 : SumOk 7735328 129277 2781 961 384 (-28974) := join (v:=7735328) (i:=129277) (s:=2781) (a:=961) (n:=192) (m:=192) (z:=(-51909)) (w:=22935) t423282_423283 t423283_423284
private theorem t423280_423284 : SumOk 7735328 129277 2781 577 768 (-70565) := join (v:=7735328) (i:=129277) (s:=2781) (a:=577) (n:=384) (m:=384) (z:=(-41591)) (w:=(-28974)) t423280_423282 t423282_423284
private theorem t423277_423284 : SumOk 7735328 129277 2781 1 1344 8813 := join (v:=7735328) (i:=129277) (s:=2781) (a:=1) (n:=576) (m:=768) (z:=79378) (w:=(-70565)) t423277_423280 t423280_423284
private theorem t423284_423285 : SumOk 7735328 129277 2781 1345 192 (-994) := Fast.checkedFast (by decide +kernel)
private theorem t423285_423286 : SumOk 7735328 129277 2781 1537 192 (-13555) := Fast.checkedFast (by decide +kernel)
private theorem t423284_423286 : SumOk 7735328 129277 2781 1345 384 (-14549) := join (v:=7735328) (i:=129277) (s:=2781) (a:=1345) (n:=192) (m:=192) (z:=(-994)) (w:=(-13555)) t423284_423285 t423285_423286
private theorem t423286_423287 : SumOk 7735328 129277 2781 1729 192 2172 := Fast.checkedFast (by decide +kernel)
private theorem t423287_423288 : SumOk 7735328 129277 2781 1921 192 5386 := Fast.checkedFast (by decide +kernel)
private theorem t423286_423288 : SumOk 7735328 129277 2781 1729 384 7558 := join (v:=7735328) (i:=129277) (s:=2781) (a:=1729) (n:=192) (m:=192) (z:=2172) (w:=5386) t423286_423287 t423287_423288
private theorem t423284_423288 : SumOk 7735328 129277 2781 1345 768 (-6991) := join (v:=7735328) (i:=129277) (s:=2781) (a:=1345) (n:=384) (m:=384) (z:=(-14549)) (w:=7558) t423284_423286 t423286_423288
private theorem t423288_423289 : SumOk 7735328 129277 2781 2113 192 711 := Fast.checkedFast (by decide +kernel)
private theorem t423289_423290 : SumOk 7735328 129277 2781 2305 192 950 := Fast.checkedFast (by decide +kernel)
private theorem t423288_423290 : SumOk 7735328 129277 2781 2113 384 1661 := join (v:=7735328) (i:=129277) (s:=2781) (a:=2113) (n:=192) (m:=192) (z:=711) (w:=950) t423288_423289 t423289_423290
private theorem t423290_423291 : SumOk 7735328 129277 2781 2497 192 (-291) := Fast.checkedFast (by decide +kernel)
private theorem t423291_423292 : SumOk 7735328 129277 2781 2689 93 (-3191) := Fast.checkedFast (by decide +kernel)
private theorem t423290_423292 : SumOk 7735328 129277 2781 2497 285 (-3482) := join (v:=7735328) (i:=129277) (s:=2781) (a:=2497) (n:=192) (m:=93) (z:=(-291)) (w:=(-3191)) t423290_423291 t423291_423292
private theorem t423288_423292 : SumOk 7735328 129277 2781 2113 669 (-1821) := join (v:=7735328) (i:=129277) (s:=2781) (a:=2113) (n:=384) (m:=285) (z:=1661) (w:=(-3482)) t423288_423290 t423290_423292
private theorem t423284_423292 : SumOk 7735328 129277 2781 1345 1437 (-8812) := join (v:=7735328) (i:=129277) (s:=2781) (a:=1345) (n:=768) (m:=669) (z:=(-6991)) (w:=(-1821)) t423284_423288 t423288_423292
private theorem t423277_423292 : SumOk 7735328 129277 2781 1 2781 1 := join (v:=7735328) (i:=129277) (s:=2781) (a:=1) (n:=1344) (m:=1437) (z:=8813) (w:=(-8812)) t423277_423284 t423284_423292
public theorem p8 : SumOk 7735328 129277 2781 1 2781 1 := t423277_423292
private theorem t423292_423293 : SumOk 7735088 129281 2781 1 192 (-106373) := Fast.checkedFast (by decide +kernel)
private theorem t423293_423294 : SumOk 7735088 129281 2781 193 192 112500 := Fast.checkedFast (by decide +kernel)
private theorem t423294_423295 : SumOk 7735088 129281 2781 385 192 73249 := Fast.checkedFast (by decide +kernel)
private theorem t423293_423295 : SumOk 7735088 129281 2781 193 384 185749 := join (v:=7735088) (i:=129281) (s:=2781) (a:=193) (n:=192) (m:=192) (z:=112500) (w:=73249) t423293_423294 t423294_423295
private theorem t423292_423295 : SumOk 7735088 129281 2781 1 576 79376 := join (v:=7735088) (i:=129281) (s:=2781) (a:=1) (n:=192) (m:=384) (z:=(-106373)) (w:=185749) t423292_423293 t423293_423295
private theorem t423295_423296 : SumOk 7735088 129281 2781 577 192 (-77958) := Fast.checkedFast (by decide +kernel)
private theorem t423296_423297 : SumOk 7735088 129281 2781 769 192 36374 := Fast.checkedFast (by decide +kernel)
private theorem t423295_423297 : SumOk 7735088 129281 2781 577 384 (-41584) := join (v:=7735088) (i:=129281) (s:=2781) (a:=577) (n:=192) (m:=192) (z:=(-77958)) (w:=36374) t423295_423296 t423296_423297
private theorem t423297_423298 : SumOk 7735088 129281 2781 961 192 (-51891) := Fast.checkedFast (by decide +kernel)
private theorem t423298_423299 : SumOk 7735088 129281 2781 1153 192 22945 := Fast.checkedFast (by decide +kernel)
private theorem t423297_423299 : SumOk 7735088 129281 2781 961 384 (-28946) := join (v:=7735088) (i:=129281) (s:=2781) (a:=961) (n:=192) (m:=192) (z:=(-51891)) (w:=22945) t423297_423298 t423298_423299
private theorem t423295_423299 : SumOk 7735088 129281 2781 577 768 (-70530) := join (v:=7735088) (i:=129281) (s:=2781) (a:=577) (n:=384) (m:=384) (z:=(-41584)) (w:=(-28946)) t423295_423297 t423297_423299
private theorem t423292_423299 : SumOk 7735088 129281 2781 1 1344 8846 := join (v:=7735088) (i:=129281) (s:=2781) (a:=1) (n:=576) (m:=768) (z:=79376) (w:=(-70530)) t423292_423295 t423295_423299
private theorem t423299_423300 : SumOk 7735088 129281 2781 1345 192 (-998) := Fast.checkedFast (by decide +kernel)
private theorem t423300_423301 : SumOk 7735088 129281 2781 1537 192 (-13569) := Fast.checkedFast (by decide +kernel)
private theorem t423299_423301 : SumOk 7735088 129281 2781 1345 384 (-14567) := join (v:=7735088) (i:=129281) (s:=2781) (a:=1345) (n:=192) (m:=192) (z:=(-998)) (w:=(-13569)) t423299_423300 t423300_423301
private theorem t423301_423302 : SumOk 7735088 129281 2781 1729 192 2170 := Fast.checkedFast (by decide +kernel)
private theorem t423302_423303 : SumOk 7735088 129281 2781 1921 192 5381 := Fast.checkedFast (by decide +kernel)
private theorem t423301_423303 : SumOk 7735088 129281 2781 1729 384 7551 := join (v:=7735088) (i:=129281) (s:=2781) (a:=1729) (n:=192) (m:=192) (z:=2170) (w:=5381) t423301_423302 t423302_423303
private theorem t423299_423303 : SumOk 7735088 129281 2781 1345 768 (-7016) := join (v:=7735088) (i:=129281) (s:=2781) (a:=1345) (n:=384) (m:=384) (z:=(-14567)) (w:=7551) t423299_423301 t423301_423303
private theorem t423303_423304 : SumOk 7735088 129281 2781 2113 192 705 := Fast.checkedFast (by decide +kernel)
private theorem t423304_423305 : SumOk 7735088 129281 2781 2305 192 949 := Fast.checkedFast (by decide +kernel)
private theorem t423303_423305 : SumOk 7735088 129281 2781 2113 384 1654 := join (v:=7735088) (i:=129281) (s:=2781) (a:=2113) (n:=192) (m:=192) (z:=705) (w:=949) t423303_423304 t423304_423305
private theorem t423305_423306 : SumOk 7735088 129281 2781 2497 192 (-297) := Fast.checkedFast (by decide +kernel)
private theorem t423306_423307 : SumOk 7735088 129281 2781 2689 93 (-3186) := Fast.checkedFast (by decide +kernel)
private theorem t423305_423307 : SumOk 7735088 129281 2781 2497 285 (-3483) := join (v:=7735088) (i:=129281) (s:=2781) (a:=2497) (n:=192) (m:=93) (z:=(-297)) (w:=(-3186)) t423305_423306 t423306_423307
private theorem t423303_423307 : SumOk 7735088 129281 2781 2113 669 (-1829) := join (v:=7735088) (i:=129281) (s:=2781) (a:=2113) (n:=384) (m:=285) (z:=1654) (w:=(-3483)) t423303_423305 t423305_423307
private theorem t423299_423307 : SumOk 7735088 129281 2781 1345 1437 (-8845) := join (v:=7735088) (i:=129281) (s:=2781) (a:=1345) (n:=768) (m:=669) (z:=(-7016)) (w:=(-1829)) t423299_423303 t423303_423307
private theorem t423292_423307 : SumOk 7735088 129281 2781 1 2781 1 := join (v:=7735088) (i:=129281) (s:=2781) (a:=1) (n:=1344) (m:=1437) (z:=8846) (w:=(-8845)) t423292_423299 t423299_423307
public theorem p9 : SumOk 7735088 129281 2781 1 2781 1 := t423292_423307
private theorem t423307_423308 : SumOk 7734729 129287 2781 1 192 (-106378) := Fast.checkedFast (by decide +kernel)
private theorem t423308_423309 : SumOk 7734729 129287 2781 193 192 112496 := Fast.checkedFast (by decide +kernel)
private theorem t423309_423310 : SumOk 7734729 129287 2781 385 192 73234 := Fast.checkedFast (by decide +kernel)
private theorem t423308_423310 : SumOk 7734729 129287 2781 193 384 185730 := join (v:=7734729) (i:=129287) (s:=2781) (a:=193) (n:=192) (m:=192) (z:=112496) (w:=73234) t423308_423309 t423309_423310
private theorem t423307_423310 : SumOk 7734729 129287 2781 1 576 79352 := join (v:=7734729) (i:=129287) (s:=2781) (a:=1) (n:=192) (m:=384) (z:=(-106378)) (w:=185730) t423307_423308 t423308_423310
private theorem t423310_423311 : SumOk 7734729 129287 2781 577 192 (-77942) := Fast.checkedFast (by decide +kernel)
private theorem t423311_423312 : SumOk 7734729 129287 2781 769 192 36385 := Fast.checkedFast (by decide +kernel)
private theorem t423310_423312 : SumOk 7734729 129287 2781 577 384 (-41557) := join (v:=7734729) (i:=129287) (s:=2781) (a:=577) (n:=192) (m:=192) (z:=(-77942)) (w:=36385) t423310_423311 t423311_423312
private theorem t423312_423313 : SumOk 7734729 129287 2781 961 192 (-51891) := Fast.checkedFast (by decide +kernel)
private theorem t423313_423314 : SumOk 7734729 129287 2781 1153 192 22941 := Fast.checkedFast (by decide +kernel)
private theorem t423312_423314 : SumOk 7734729 129287 2781 961 384 (-28950) := join (v:=7734729) (i:=129287) (s:=2781) (a:=961) (n:=192) (m:=192) (z:=(-51891)) (w:=22941) t423312_423313 t423313_423314
private theorem t423310_423314 : SumOk 7734729 129287 2781 577 768 (-70507) := join (v:=7734729) (i:=129287) (s:=2781) (a:=577) (n:=384) (m:=384) (z:=(-41557)) (w:=(-28950)) t423310_423312 t423312_423314
private theorem t423307_423314 : SumOk 7734729 129287 2781 1 1344 8845 := join (v:=7734729) (i:=129287) (s:=2781) (a:=1) (n:=576) (m:=768) (z:=79352) (w:=(-70507)) t423307_423310 t423310_423314
private theorem t423314_423315 : SumOk 7734729 129287 2781 1345 192 (-1001) := Fast.checkedFast (by decide +kernel)
private theorem t423315_423316 : SumOk 7734729 129287 2781 1537 192 (-13563) := Fast.checkedFast (by decide +kernel)
private theorem t423314_423316 : SumOk 7734729 129287 2781 1345 384 (-14564) := join (v:=7734729) (i:=129287) (s:=2781) (a:=1345) (n:=192) (m:=192) (z:=(-1001)) (w:=(-13563)) t423314_423315 t423315_423316
private theorem t423316_423317 : SumOk 7734729 129287 2781 1729 192 2163 := Fast.checkedFast (by decide +kernel)
private theorem t423317_423318 : SumOk 7734729 129287 2781 1921 192 5378 := Fast.checkedFast (by decide +kernel)
private theorem t423316_423318 : SumOk 7734729 129287 2781 1729 384 7541 := join (v:=7734729) (i:=129287) (s:=2781) (a:=1729) (n:=192) (m:=192) (z:=2163) (w:=5378) t423316_423317 t423317_423318
private theorem t423314_423318 : SumOk 7734729 129287 2781 1345 768 (-7023) := join (v:=7734729) (i:=129287) (s:=2781) (a:=1345) (n:=384) (m:=384) (z:=(-14564)) (w:=7541) t423314_423316 t423316_423318
private theorem t423318_423319 : SumOk 7734729 129287 2781 2113 192 709 := Fast.checkedFast (by decide +kernel)
private theorem t423319_423320 : SumOk 7734729 129287 2781 2305 192 949 := Fast.checkedFast (by decide +kernel)
private theorem t423318_423320 : SumOk 7734729 129287 2781 2113 384 1658 := join (v:=7734729) (i:=129287) (s:=2781) (a:=2113) (n:=192) (m:=192) (z:=709) (w:=949) t423318_423319 t423319_423320
private theorem t423320_423321 : SumOk 7734729 129287 2781 2497 192 (-299) := Fast.checkedFast (by decide +kernel)
private theorem t423321_423322 : SumOk 7734729 129287 2781 2689 93 (-3180) := Fast.checkedFast (by decide +kernel)
private theorem t423320_423322 : SumOk 7734729 129287 2781 2497 285 (-3479) := join (v:=7734729) (i:=129287) (s:=2781) (a:=2497) (n:=192) (m:=93) (z:=(-299)) (w:=(-3180)) t423320_423321 t423321_423322
private theorem t423318_423322 : SumOk 7734729 129287 2781 2113 669 (-1821) := join (v:=7734729) (i:=129287) (s:=2781) (a:=2113) (n:=384) (m:=285) (z:=1658) (w:=(-3479)) t423318_423320 t423320_423322
private theorem t423314_423322 : SumOk 7734729 129287 2781 1345 1437 (-8844) := join (v:=7734729) (i:=129287) (s:=2781) (a:=1345) (n:=768) (m:=669) (z:=(-7023)) (w:=(-1821)) t423314_423318 t423318_423322
private theorem t423307_423322 : SumOk 7734729 129287 2781 1 2781 1 := join (v:=7734729) (i:=129287) (s:=2781) (a:=1) (n:=1344) (m:=1437) (z:=8845) (w:=(-8844)) t423307_423314 t423314_423322
public theorem p10 : SumOk 7734729 129287 2781 1 2781 1 := t423307_423322
private theorem t423322_423323 : SumOk 7734610 129289 2781 1 192 (-106379) := Fast.checkedFast (by decide +kernel)
private theorem t423323_423324 : SumOk 7734610 129289 2781 193 192 112497 := Fast.checkedFast (by decide +kernel)
private theorem t423324_423325 : SumOk 7734610 129289 2781 385 192 73238 := Fast.checkedFast (by decide +kernel)
private theorem t423323_423325 : SumOk 7734610 129289 2781 193 384 185735 := join (v:=7734610) (i:=129289) (s:=2781) (a:=193) (n:=192) (m:=192) (z:=112497) (w:=73238) t423323_423324 t423324_423325
private theorem t423322_423325 : SumOk 7734610 129289 2781 1 576 79356 := join (v:=7734610) (i:=129289) (s:=2781) (a:=1) (n:=192) (m:=384) (z:=(-106379)) (w:=185735) t423322_423323 t423323_423325
private theorem t423325_423326 : SumOk 7734610 129289 2781 577 192 (-77940) := Fast.checkedFast (by decide +kernel)
private theorem t423326_423327 : SumOk 7734610 129289 2781 769 192 36387 := Fast.checkedFast (by decide +kernel)
private theorem t423325_423327 : SumOk 7734610 129289 2781 577 384 (-41553) := join (v:=7734610) (i:=129289) (s:=2781) (a:=577) (n:=192) (m:=192) (z:=(-77940)) (w:=36387) t423325_423326 t423326_423327
private theorem t423327_423328 : SumOk 7734610 129289 2781 961 192 (-51882) := Fast.checkedFast (by decide +kernel)
private theorem t423328_423329 : SumOk 7734610 129289 2781 1153 192 22936 := Fast.checkedFast (by decide +kernel)
private theorem t423327_423329 : SumOk 7734610 129289 2781 961 384 (-28946) := join (v:=7734610) (i:=129289) (s:=2781) (a:=961) (n:=192) (m:=192) (z:=(-51882)) (w:=22936) t423327_423328 t423328_423329
private theorem t423325_423329 : SumOk 7734610 129289 2781 577 768 (-70499) := join (v:=7734610) (i:=129289) (s:=2781) (a:=577) (n:=384) (m:=384) (z:=(-41553)) (w:=(-28946)) t423325_423327 t423327_423329
private theorem t423322_423329 : SumOk 7734610 129289 2781 1 1344 8857 := join (v:=7734610) (i:=129289) (s:=2781) (a:=1) (n:=576) (m:=768) (z:=79356) (w:=(-70499)) t423322_423325 t423325_423329
private theorem t423329_423330 : SumOk 7734610 129289 2781 1345 192 (-1001) := Fast.checkedFast (by decide +kernel)
private theorem t423330_423331 : SumOk 7734610 129289 2781 1537 192 (-13564) := Fast.checkedFast (by decide +kernel)
private theorem t423329_423331 : SumOk 7734610 129289 2781 1345 384 (-14565) := join (v:=7734610) (i:=129289) (s:=2781) (a:=1345) (n:=192) (m:=192) (z:=(-1001)) (w:=(-13564)) t423329_423330 t423330_423331
private theorem t423331_423332 : SumOk 7734610 129289 2781 1729 192 2157 := Fast.checkedFast (by decide +kernel)
private theorem t423332_423333 : SumOk 7734610 129289 2781 1921 192 5378 := Fast.checkedFast (by decide +kernel)
private theorem t423331_423333 : SumOk 7734610 129289 2781 1729 384 7535 := join (v:=7734610) (i:=129289) (s:=2781) (a:=1729) (n:=192) (m:=192) (z:=2157) (w:=5378) t423331_423332 t423332_423333
private theorem t423329_423333 : SumOk 7734610 129289 2781 1345 768 (-7030) := join (v:=7734610) (i:=129289) (s:=2781) (a:=1345) (n:=384) (m:=384) (z:=(-14565)) (w:=7535) t423329_423331 t423331_423333
private theorem t423333_423334 : SumOk 7734610 129289 2781 2113 192 710 := Fast.checkedFast (by decide +kernel)
private theorem t423334_423335 : SumOk 7734610 129289 2781 2305 192 948 := Fast.checkedFast (by decide +kernel)
private theorem t423333_423335 : SumOk 7734610 129289 2781 2113 384 1658 := join (v:=7734610) (i:=129289) (s:=2781) (a:=2113) (n:=192) (m:=192) (z:=710) (w:=948) t423333_423334 t423334_423335
private theorem t423335_423336 : SumOk 7734610 129289 2781 2497 192 (-302) := Fast.checkedFast (by decide +kernel)
private theorem t423336_423337 : SumOk 7734610 129289 2781 2689 93 (-3182) := Fast.checkedFast (by decide +kernel)
private theorem t423335_423337 : SumOk 7734610 129289 2781 2497 285 (-3484) := join (v:=7734610) (i:=129289) (s:=2781) (a:=2497) (n:=192) (m:=93) (z:=(-302)) (w:=(-3182)) t423335_423336 t423336_423337
private theorem t423333_423337 : SumOk 7734610 129289 2781 2113 669 (-1826) := join (v:=7734610) (i:=129289) (s:=2781) (a:=2113) (n:=384) (m:=285) (z:=1658) (w:=(-3484)) t423333_423335 t423335_423337
private theorem t423329_423337 : SumOk 7734610 129289 2781 1345 1437 (-8856) := join (v:=7734610) (i:=129289) (s:=2781) (a:=1345) (n:=768) (m:=669) (z:=(-7030)) (w:=(-1826)) t423329_423333 t423333_423337
private theorem t423322_423337 : SumOk 7734610 129289 2781 1 2781 1 := join (v:=7734610) (i:=129289) (s:=2781) (a:=1) (n:=1344) (m:=1437) (z:=8857) (w:=(-8856)) t423322_423329 t423329_423337
public theorem p11 : SumOk 7734610 129289 2781 1 2781 1 := t423322_423337
private theorem t423337_423338 : SumOk 7734370 129293 2781 1 192 (-106377) := Fast.checkedFast (by decide +kernel)
private theorem t423338_423339 : SumOk 7734370 129293 2781 193 192 112481 := Fast.checkedFast (by decide +kernel)
private theorem t423339_423340 : SumOk 7734370 129293 2781 385 192 73234 := Fast.checkedFast (by decide +kernel)
private theorem t423338_423340 : SumOk 7734370 129293 2781 193 384 185715 := join (v:=7734370) (i:=129293) (s:=2781) (a:=193) (n:=192) (m:=192) (z:=112481) (w:=73234) t423338_423339 t423339_423340
private theorem t423337_423340 : SumOk 7734370 129293 2781 1 576 79338 := join (v:=7734370) (i:=129293) (s:=2781) (a:=1) (n:=192) (m:=384) (z:=(-106377)) (w:=185715) t423337_423338 t423338_423340
private theorem t423340_423341 : SumOk 7734370 129293 2781 577 192 (-77922) := Fast.checkedFast (by decide +kernel)
private theorem t423341_423342 : SumOk 7734370 129293 2781 769 192 36383 := Fast.checkedFast (by decide +kernel)
private theorem t423340_423342 : SumOk 7734370 129293 2781 577 384 (-41539) := join (v:=7734370) (i:=129293) (s:=2781) (a:=577) (n:=192) (m:=192) (z:=(-77922)) (w:=36383) t423340_423341 t423341_423342
private theorem t423342_423343 : SumOk 7734370 129293 2781 961 192 (-51873) := Fast.checkedFast (by decide +kernel)
private theorem t423343_423344 : SumOk 7734370 129293 2781 1153 192 22928 := Fast.checkedFast (by decide +kernel)
private theorem t423342_423344 : SumOk 7734370 129293 2781 961 384 (-28945) := join (v:=7734370) (i:=129293) (s:=2781) (a:=961) (n:=192) (m:=192) (z:=(-51873)) (w:=22928) t423342_423343 t423343_423344
private theorem t423340_423344 : SumOk 7734370 129293 2781 577 768 (-70484) := join (v:=7734370) (i:=129293) (s:=2781) (a:=577) (n:=384) (m:=384) (z:=(-41539)) (w:=(-28945)) t423340_423342 t423342_423344
private theorem t423337_423344 : SumOk 7734370 129293 2781 1 1344 8854 := join (v:=7734370) (i:=129293) (s:=2781) (a:=1) (n:=576) (m:=768) (z:=79338) (w:=(-70484)) t423337_423340 t423340_423344
private theorem t423344_423345 : SumOk 7734370 129293 2781 1345 192 (-999) := Fast.checkedFast (by decide +kernel)
private theorem t423345_423346 : SumOk 7734370 129293 2781 1537 192 (-13558) := Fast.checkedFast (by decide +kernel)
private theorem t423344_423346 : SumOk 7734370 129293 2781 1345 384 (-14557) := join (v:=7734370) (i:=129293) (s:=2781) (a:=1345) (n:=192) (m:=192) (z:=(-999)) (w:=(-13558)) t423344_423345 t423345_423346
private theorem t423346_423347 : SumOk 7734370 129293 2781 1729 192 2154 := Fast.checkedFast (by decide +kernel)
private theorem t423347_423348 : SumOk 7734370 129293 2781 1921 192 5378 := Fast.checkedFast (by decide +kernel)
private theorem t423346_423348 : SumOk 7734370 129293 2781 1729 384 7532 := join (v:=7734370) (i:=129293) (s:=2781) (a:=1729) (n:=192) (m:=192) (z:=2154) (w:=5378) t423346_423347 t423347_423348
private theorem t423344_423348 : SumOk 7734370 129293 2781 1345 768 (-7025) := join (v:=7734370) (i:=129293) (s:=2781) (a:=1345) (n:=384) (m:=384) (z:=(-14557)) (w:=7532) t423344_423346 t423346_423348
private theorem t423348_423349 : SumOk 7734370 129293 2781 2113 192 713 := Fast.checkedFast (by decide +kernel)
private theorem t423349_423350 : SumOk 7734370 129293 2781 2305 192 943 := Fast.checkedFast (by decide +kernel)
private theorem t423348_423350 : SumOk 7734370 129293 2781 2113 384 1656 := join (v:=7734370) (i:=129293) (s:=2781) (a:=2113) (n:=192) (m:=192) (z:=713) (w:=943) t423348_423349 t423349_423350
private theorem t423350_423351 : SumOk 7734370 129293 2781 2497 192 (-303) := Fast.checkedFast (by decide +kernel)
private theorem t423351_423352 : SumOk 7734370 129293 2781 2689 93 (-3181) := Fast.checkedFast (by decide +kernel)
private theorem t423350_423352 : SumOk 7734370 129293 2781 2497 285 (-3484) := join (v:=7734370) (i:=129293) (s:=2781) (a:=2497) (n:=192) (m:=93) (z:=(-303)) (w:=(-3181)) t423350_423351 t423351_423352
private theorem t423348_423352 : SumOk 7734370 129293 2781 2113 669 (-1828) := join (v:=7734370) (i:=129293) (s:=2781) (a:=2113) (n:=384) (m:=285) (z:=1656) (w:=(-3484)) t423348_423350 t423350_423352
private theorem t423344_423352 : SumOk 7734370 129293 2781 1345 1437 (-8853) := join (v:=7734370) (i:=129293) (s:=2781) (a:=1345) (n:=768) (m:=669) (z:=(-7025)) (w:=(-1828)) t423344_423348 t423348_423352
private theorem t423337_423352 : SumOk 7734370 129293 2781 1 2781 1 := join (v:=7734370) (i:=129293) (s:=2781) (a:=1) (n:=1344) (m:=1437) (z:=8854) (w:=(-8853)) t423337_423344 t423344_423352
public theorem p12 : SumOk 7734370 129293 2781 1 2781 1 := t423337_423352
private theorem t423352_423353 : SumOk 7733174 129313 2780 1 192 (-106371) := Fast.checkedFast (by decide +kernel)
private theorem t423353_423354 : SumOk 7733174 129313 2780 193 192 112492 := Fast.checkedFast (by decide +kernel)
private theorem t423354_423355 : SumOk 7733174 129313 2780 385 192 73209 := Fast.checkedFast (by decide +kernel)
private theorem t423353_423355 : SumOk 7733174 129313 2780 193 384 185701 := join (v:=7733174) (i:=129313) (s:=2780) (a:=193) (n:=192) (m:=192) (z:=112492) (w:=73209) t423353_423354 t423354_423355
private theorem t423352_423355 : SumOk 7733174 129313 2780 1 576 79330 := join (v:=7733174) (i:=129313) (s:=2780) (a:=1) (n:=192) (m:=384) (z:=(-106371)) (w:=185701) t423352_423353 t423353_423355
private theorem t423355_423356 : SumOk 7733174 129313 2780 577 192 (-77923) := Fast.checkedFast (by decide +kernel)
private theorem t423356_423357 : SumOk 7733174 129313 2780 769 192 36372 := Fast.checkedFast (by decide +kernel)
private theorem t423355_423357 : SumOk 7733174 129313 2780 577 384 (-41551) := join (v:=7733174) (i:=129313) (s:=2780) (a:=577) (n:=192) (m:=192) (z:=(-77923)) (w:=36372) t423355_423356 t423356_423357
private theorem t423357_423358 : SumOk 7733174 129313 2780 961 192 (-51873) := Fast.checkedFast (by decide +kernel)
private theorem t423358_423359 : SumOk 7733174 129313 2780 1153 192 22933 := Fast.checkedFast (by decide +kernel)
private theorem t423357_423359 : SumOk 7733174 129313 2780 961 384 (-28940) := join (v:=7733174) (i:=129313) (s:=2780) (a:=961) (n:=192) (m:=192) (z:=(-51873)) (w:=22933) t423357_423358 t423358_423359
private theorem t423355_423359 : SumOk 7733174 129313 2780 577 768 (-70491) := join (v:=7733174) (i:=129313) (s:=2780) (a:=577) (n:=384) (m:=384) (z:=(-41551)) (w:=(-28940)) t423355_423357 t423357_423359
private theorem t423352_423359 : SumOk 7733174 129313 2780 1 1344 8839 := join (v:=7733174) (i:=129313) (s:=2780) (a:=1) (n:=576) (m:=768) (z:=79330) (w:=(-70491)) t423352_423355 t423355_423359
private theorem t423359_423360 : SumOk 7733174 129313 2780 1345 192 (-1008) := Fast.checkedFast (by decide +kernel)
private theorem t423360_423361 : SumOk 7733174 129313 2780 1537 192 (-13566) := Fast.checkedFast (by decide +kernel)
private theorem t423359_423361 : SumOk 7733174 129313 2780 1345 384 (-14574) := join (v:=7733174) (i:=129313) (s:=2780) (a:=1345) (n:=192) (m:=192) (z:=(-1008)) (w:=(-13566)) t423359_423360 t423360_423361
private theorem t423361_423362 : SumOk 7733174 129313 2780 1729 192 2168 := Fast.checkedFast (by decide +kernel)
private theorem t423362_423363 : SumOk 7733174 129313 2780 1921 192 5384 := Fast.checkedFast (by decide +kernel)
private theorem t423361_423363 : SumOk 7733174 129313 2780 1729 384 7552 := join (v:=7733174) (i:=129313) (s:=2780) (a:=1729) (n:=192) (m:=192) (z:=2168) (w:=5384) t423361_423362 t423362_423363
private theorem t423359_423363 : SumOk 7733174 129313 2780 1345 768 (-7022) := join (v:=7733174) (i:=129313) (s:=2780) (a:=1345) (n:=384) (m:=384) (z:=(-14574)) (w:=7552) t423359_423361 t423361_423363
private theorem t423363_423364 : SumOk 7733174 129313 2780 2113 192 718 := Fast.checkedFast (by decide +kernel)
private theorem t423364_423365 : SumOk 7733174 129313 2780 2305 192 940 := Fast.checkedFast (by decide +kernel)
private theorem t423363_423365 : SumOk 7733174 129313 2780 2113 384 1658 := join (v:=7733174) (i:=129313) (s:=2780) (a:=2113) (n:=192) (m:=192) (z:=718) (w:=940) t423363_423364 t423364_423365
private theorem t423365_423366 : SumOk 7733174 129313 2780 2497 192 (-306) := Fast.checkedFast (by decide +kernel)
private theorem t423366_423367 : SumOk 7733174 129313 2780 2689 92 (-3168) := Fast.checkedFast (by decide +kernel)
private theorem t423365_423367 : SumOk 7733174 129313 2780 2497 284 (-3474) := join (v:=7733174) (i:=129313) (s:=2780) (a:=2497) (n:=192) (m:=92) (z:=(-306)) (w:=(-3168)) t423365_423366 t423366_423367
private theorem t423363_423367 : SumOk 7733174 129313 2780 2113 668 (-1816) := join (v:=7733174) (i:=129313) (s:=2780) (a:=2113) (n:=384) (m:=284) (z:=1658) (w:=(-3474)) t423363_423365 t423365_423367
private theorem t423359_423367 : SumOk 7733174 129313 2780 1345 1436 (-8838) := join (v:=7733174) (i:=129313) (s:=2780) (a:=1345) (n:=768) (m:=668) (z:=(-7022)) (w:=(-1816)) t423359_423363 t423363_423367
private theorem t423352_423367 : SumOk 7733174 129313 2780 1 2780 1 := join (v:=7733174) (i:=129313) (s:=2780) (a:=1) (n:=1344) (m:=1436) (z:=8839) (w:=(-8838)) t423352_423359 t423359_423367
public theorem p13 : SumOk 7733174 129313 2780 1 2780 1 := t423352_423367
private theorem t423367_423368 : SumOk 7731500 129341 2780 1 192 (-106358) := Fast.checkedFast (by decide +kernel)
private theorem t423368_423369 : SumOk 7731500 129341 2780 193 192 112450 := Fast.checkedFast (by decide +kernel)
private theorem t423369_423370 : SumOk 7731500 129341 2780 385 192 73202 := Fast.checkedFast (by decide +kernel)
private theorem t423368_423370 : SumOk 7731500 129341 2780 193 384 185652 := join (v:=7731500) (i:=129341) (s:=2780) (a:=193) (n:=192) (m:=192) (z:=112450) (w:=73202) t423368_423369 t423369_423370
private theorem t423367_423370 : SumOk 7731500 129341 2780 1 576 79294 := join (v:=7731500) (i:=129341) (s:=2780) (a:=1) (n:=192) (m:=384) (z:=(-106358)) (w:=185652) t423367_423368 t423368_423370
private theorem t423370_423371 : SumOk 7731500 129341 2780 577 192 (-77886) := Fast.checkedFast (by decide +kernel)
private theorem t423371_423372 : SumOk 7731500 129341 2780 769 192 36374 := Fast.checkedFast (by decide +kernel)
private theorem t423370_423372 : SumOk 7731500 129341 2780 577 384 (-41512) := join (v:=7731500) (i:=129341) (s:=2780) (a:=577) (n:=192) (m:=192) (z:=(-77886)) (w:=36374) t423370_423371 t423371_423372
private theorem t423372_423373 : SumOk 7731500 129341 2780 961 192 (-51872) := Fast.checkedFast (by decide +kernel)
private theorem t423373_423374 : SumOk 7731500 129341 2780 1153 192 22939 := Fast.checkedFast (by decide +kernel)
private theorem t423372_423374 : SumOk 7731500 129341 2780 961 384 (-28933) := join (v:=7731500) (i:=129341) (s:=2780) (a:=961) (n:=192) (m:=192) (z:=(-51872)) (w:=22939) t423372_423373 t423373_423374
private theorem t423370_423374 : SumOk 7731500 129341 2780 577 768 (-70445) := join (v:=7731500) (i:=129341) (s:=2780) (a:=577) (n:=384) (m:=384) (z:=(-41512)) (w:=(-28933)) t423370_423372 t423372_423374
private theorem t423367_423374 : SumOk 7731500 129341 2780 1 1344 8849 := join (v:=7731500) (i:=129341) (s:=2780) (a:=1) (n:=576) (m:=768) (z:=79294) (w:=(-70445)) t423367_423370 t423370_423374
private theorem t423374_423375 : SumOk 7731500 129341 2780 1345 192 (-1004) := Fast.checkedFast (by decide +kernel)
private theorem t423375_423376 : SumOk 7731500 129341 2780 1537 192 (-13555) := Fast.checkedFast (by decide +kernel)
private theorem t423374_423376 : SumOk 7731500 129341 2780 1345 384 (-14559) := join (v:=7731500) (i:=129341) (s:=2780) (a:=1345) (n:=192) (m:=192) (z:=(-1004)) (w:=(-13555)) t423374_423375 t423375_423376
private theorem t423376_423377 : SumOk 7731500 129341 2780 1729 192 2168 := Fast.checkedFast (by decide +kernel)
private theorem t423377_423378 : SumOk 7731500 129341 2780 1921 192 5381 := Fast.checkedFast (by decide +kernel)
private theorem t423376_423378 : SumOk 7731500 129341 2780 1729 384 7549 := join (v:=7731500) (i:=129341) (s:=2780) (a:=1729) (n:=192) (m:=192) (z:=2168) (w:=5381) t423376_423377 t423377_423378
private theorem t423374_423378 : SumOk 7731500 129341 2780 1345 768 (-7010) := join (v:=7731500) (i:=129341) (s:=2780) (a:=1345) (n:=384) (m:=384) (z:=(-14559)) (w:=7549) t423374_423376 t423376_423378
private theorem t423378_423379 : SumOk 7731500 129341 2780 2113 192 720 := Fast.checkedFast (by decide +kernel)
private theorem t423379_423380 : SumOk 7731500 129341 2780 2305 192 925 := Fast.checkedFast (by decide +kernel)
private theorem t423378_423380 : SumOk 7731500 129341 2780 2113 384 1645 := join (v:=7731500) (i:=129341) (s:=2780) (a:=2113) (n:=192) (m:=192) (z:=720) (w:=925) t423378_423379 t423379_423380
private theorem t423380_423381 : SumOk 7731500 129341 2780 2497 192 (-323) := Fast.checkedFast (by decide +kernel)
private theorem t423381_423382 : SumOk 7731500 129341 2780 2689 92 (-3160) := Fast.checkedFast (by decide +kernel)
private theorem t423380_423382 : SumOk 7731500 129341 2780 2497 284 (-3483) := join (v:=7731500) (i:=129341) (s:=2780) (a:=2497) (n:=192) (m:=92) (z:=(-323)) (w:=(-3160)) t423380_423381 t423381_423382
private theorem t423378_423382 : SumOk 7731500 129341 2780 2113 668 (-1838) := join (v:=7731500) (i:=129341) (s:=2780) (a:=2113) (n:=384) (m:=284) (z:=1645) (w:=(-3483)) t423378_423380 t423380_423382
private theorem t423374_423382 : SumOk 7731500 129341 2780 1345 1436 (-8848) := join (v:=7731500) (i:=129341) (s:=2780) (a:=1345) (n:=768) (m:=668) (z:=(-7010)) (w:=(-1838)) t423374_423378 t423378_423382
private theorem t423367_423382 : SumOk 7731500 129341 2780 1 2780 1 := join (v:=7731500) (i:=129341) (s:=2780) (a:=1) (n:=1344) (m:=1436) (z:=8849) (w:=(-8848)) t423367_423374 t423374_423382
public theorem p14 : SumOk 7731500 129341 2780 1 2780 1 := t423367_423382
private theorem t423382_423383 : SumOk 7731141 129347 2780 1 192 (-106362) := Fast.checkedFast (by decide +kernel)
private theorem t423383_423384 : SumOk 7731141 129347 2780 193 192 112465 := Fast.checkedFast (by decide +kernel)
private theorem t423384_423385 : SumOk 7731141 129347 2780 385 192 73180 := Fast.checkedFast (by decide +kernel)
private theorem t423383_423385 : SumOk 7731141 129347 2780 193 384 185645 := join (v:=7731141) (i:=129347) (s:=2780) (a:=193) (n:=192) (m:=192) (z:=112465) (w:=73180) t423383_423384 t423384_423385
private theorem t423382_423385 : SumOk 7731141 129347 2780 1 576 79283 := join (v:=7731141) (i:=129347) (s:=2780) (a:=1) (n:=192) (m:=384) (z:=(-106362)) (w:=185645) t423382_423383 t423383_423385
private theorem t423385_423386 : SumOk 7731141 129347 2780 577 192 (-77890) := Fast.checkedFast (by decide +kernel)
private theorem t423386_423387 : SumOk 7731141 129347 2780 769 192 36374 := Fast.checkedFast (by decide +kernel)
private theorem t423385_423387 : SumOk 7731141 129347 2780 577 384 (-41516) := join (v:=7731141) (i:=129347) (s:=2780) (a:=577) (n:=192) (m:=192) (z:=(-77890)) (w:=36374) t423385_423386 t423386_423387
private theorem t423387_423388 : SumOk 7731141 129347 2780 961 192 (-51873) := Fast.checkedFast (by decide +kernel)
private theorem t423388_423389 : SumOk 7731141 129347 2780 1153 192 22936 := Fast.checkedFast (by decide +kernel)
private theorem t423387_423389 : SumOk 7731141 129347 2780 961 384 (-28937) := join (v:=7731141) (i:=129347) (s:=2780) (a:=961) (n:=192) (m:=192) (z:=(-51873)) (w:=22936) t423387_423388 t423388_423389
private theorem t423385_423389 : SumOk 7731141 129347 2780 577 768 (-70453) := join (v:=7731141) (i:=129347) (s:=2780) (a:=577) (n:=384) (m:=384) (z:=(-41516)) (w:=(-28937)) t423385_423387 t423387_423389
private theorem t423382_423389 : SumOk 7731141 129347 2780 1 1344 8830 := join (v:=7731141) (i:=129347) (s:=2780) (a:=1) (n:=576) (m:=768) (z:=79283) (w:=(-70453)) t423382_423385 t423385_423389
private theorem t423389_423390 : SumOk 7731141 129347 2780 1345 192 (-1001) := Fast.checkedFast (by decide +kernel)
private theorem t423390_423391 : SumOk 7731141 129347 2780 1537 192 (-13553) := Fast.checkedFast (by decide +kernel)
private theorem t423389_423391 : SumOk 7731141 129347 2780 1345 384 (-14554) := join (v:=7731141) (i:=129347) (s:=2780) (a:=1345) (n:=192) (m:=192) (z:=(-1001)) (w:=(-13553)) t423389_423390 t423390_423391
private theorem t423391_423392 : SumOk 7731141 129347 2780 1729 192 2161 := Fast.checkedFast (by decide +kernel)
private theorem t423392_423393 : SumOk 7731141 129347 2780 1921 192 5386 := Fast.checkedFast (by decide +kernel)
private theorem t423391_423393 : SumOk 7731141 129347 2780 1729 384 7547 := join (v:=7731141) (i:=129347) (s:=2780) (a:=1729) (n:=192) (m:=192) (z:=2161) (w:=5386) t423391_423392 t423392_423393
private theorem t423389_423393 : SumOk 7731141 129347 2780 1345 768 (-7007) := join (v:=7731141) (i:=129347) (s:=2780) (a:=1345) (n:=384) (m:=384) (z:=(-14554)) (w:=7547) t423389_423391 t423391_423393
private theorem t423393_423394 : SumOk 7731141 129347 2780 2113 192 733 := Fast.checkedFast (by decide +kernel)
private theorem t423394_423395 : SumOk 7731141 129347 2780 2305 192 926 := Fast.checkedFast (by decide +kernel)
private theorem t423393_423395 : SumOk 7731141 129347 2780 2113 384 1659 := join (v:=7731141) (i:=129347) (s:=2780) (a:=2113) (n:=192) (m:=192) (z:=733) (w:=926) t423393_423394 t423394_423395
private theorem t423395_423396 : SumOk 7731141 129347 2780 2497 192 (-326) := Fast.checkedFast (by decide +kernel)
private theorem t423396_423397 : SumOk 7731141 129347 2780 2689 92 (-3155) := Fast.checkedFast (by decide +kernel)
private theorem t423395_423397 : SumOk 7731141 129347 2780 2497 284 (-3481) := join (v:=7731141) (i:=129347) (s:=2780) (a:=2497) (n:=192) (m:=92) (z:=(-326)) (w:=(-3155)) t423395_423396 t423396_423397
private theorem t423393_423397 : SumOk 7731141 129347 2780 2113 668 (-1822) := join (v:=7731141) (i:=129347) (s:=2780) (a:=2113) (n:=384) (m:=284) (z:=1659) (w:=(-3481)) t423393_423395 t423395_423397
private theorem t423389_423397 : SumOk 7731141 129347 2780 1345 1436 (-8829) := join (v:=7731141) (i:=129347) (s:=2780) (a:=1345) (n:=768) (m:=668) (z:=(-7007)) (w:=(-1822)) t423389_423393 t423393_423397
private theorem t423382_423397 : SumOk 7731141 129347 2780 1 2780 1 := join (v:=7731141) (i:=129347) (s:=2780) (a:=1) (n:=1344) (m:=1436) (z:=8830) (w:=(-8829)) t423382_423389 t423389_423397
public theorem p15 : SumOk 7731141 129347 2780 1 2780 1 := t423382_423397
private theorem t423397_423398 : SumOk 7730305 129361 2780 1 192 (-106314) := Fast.checkedFast (by decide +kernel)
private theorem t423398_423399 : SumOk 7730305 129361 2780 193 192 112425 := Fast.checkedFast (by decide +kernel)
private theorem t423399_423400 : SumOk 7730305 129361 2780 385 192 73158 := Fast.checkedFast (by decide +kernel)
private theorem t423398_423400 : SumOk 7730305 129361 2780 193 384 185583 := join (v:=7730305) (i:=129361) (s:=2780) (a:=193) (n:=192) (m:=192) (z:=112425) (w:=73158) t423398_423399 t423399_423400
private theorem t423397_423400 : SumOk 7730305 129361 2780 1 576 79269 := join (v:=7730305) (i:=129361) (s:=2780) (a:=1) (n:=192) (m:=384) (z:=(-106314)) (w:=185583) t423397_423398 t423398_423400
private theorem t423400_423401 : SumOk 7730305 129361 2780 577 192 (-77898) := Fast.checkedFast (by decide +kernel)
private theorem t423401_423402 : SumOk 7730305 129361 2780 769 192 36376 := Fast.checkedFast (by decide +kernel)
private theorem t423400_423402 : SumOk 7730305 129361 2780 577 384 (-41522) := join (v:=7730305) (i:=129361) (s:=2780) (a:=577) (n:=192) (m:=192) (z:=(-77898)) (w:=36376) t423400_423401 t423401_423402
private theorem t423402_423403 : SumOk 7730305 129361 2780 961 192 (-51862) := Fast.checkedFast (by decide +kernel)
private theorem t423403_423404 : SumOk 7730305 129361 2780 1153 192 22945 := Fast.checkedFast (by decide +kernel)
private theorem t423402_423404 : SumOk 7730305 129361 2780 961 384 (-28917) := join (v:=7730305) (i:=129361) (s:=2780) (a:=961) (n:=192) (m:=192) (z:=(-51862)) (w:=22945) t423402_423403 t423403_423404
private theorem t423400_423404 : SumOk 7730305 129361 2780 577 768 (-70439) := join (v:=7730305) (i:=129361) (s:=2780) (a:=577) (n:=384) (m:=384) (z:=(-41522)) (w:=(-28917)) t423400_423402 t423402_423404
private theorem t423397_423404 : SumOk 7730305 129361 2780 1 1344 8830 := join (v:=7730305) (i:=129361) (s:=2780) (a:=1) (n:=576) (m:=768) (z:=79269) (w:=(-70439)) t423397_423400 t423400_423404
private theorem t423404_423405 : SumOk 7730305 129361 2780 1345 192 (-997) := Fast.checkedFast (by decide +kernel)
private theorem t423405_423406 : SumOk 7730305 129361 2780 1537 192 (-13554) := Fast.checkedFast (by decide +kernel)
private theorem t423404_423406 : SumOk 7730305 129361 2780 1345 384 (-14551) := join (v:=7730305) (i:=129361) (s:=2780) (a:=1345) (n:=192) (m:=192) (z:=(-997)) (w:=(-13554)) t423404_423405 t423405_423406
private theorem t423406_423407 : SumOk 7730305 129361 2780 1729 192 2147 := Fast.checkedFast (by decide +kernel)
private theorem t423407_423408 : SumOk 7730305 129361 2780 1921 192 5372 := Fast.checkedFast (by decide +kernel)
private theorem t423406_423408 : SumOk 7730305 129361 2780 1729 384 7519 := join (v:=7730305) (i:=129361) (s:=2780) (a:=1729) (n:=192) (m:=192) (z:=2147) (w:=5372) t423406_423407 t423407_423408
private theorem t423404_423408 : SumOk 7730305 129361 2780 1345 768 (-7032) := join (v:=7730305) (i:=129361) (s:=2780) (a:=1345) (n:=384) (m:=384) (z:=(-14551)) (w:=7519) t423404_423406 t423406_423408
private theorem t423408_423409 : SumOk 7730305 129361 2780 2113 192 747 := Fast.checkedFast (by decide +kernel)
private theorem t423409_423410 : SumOk 7730305 129361 2780 2305 192 929 := Fast.checkedFast (by decide +kernel)
private theorem t423408_423410 : SumOk 7730305 129361 2780 2113 384 1676 := join (v:=7730305) (i:=129361) (s:=2780) (a:=2113) (n:=192) (m:=192) (z:=747) (w:=929) t423408_423409 t423409_423410
private theorem t423410_423411 : SumOk 7730305 129361 2780 2497 192 (-327) := Fast.checkedFast (by decide +kernel)
private theorem t423411_423412 : SumOk 7730305 129361 2780 2689 92 (-3146) := Fast.checkedFast (by decide +kernel)
private theorem t423410_423412 : SumOk 7730305 129361 2780 2497 284 (-3473) := join (v:=7730305) (i:=129361) (s:=2780) (a:=2497) (n:=192) (m:=92) (z:=(-327)) (w:=(-3146)) t423410_423411 t423411_423412
private theorem t423408_423412 : SumOk 7730305 129361 2780 2113 668 (-1797) := join (v:=7730305) (i:=129361) (s:=2780) (a:=2113) (n:=384) (m:=284) (z:=1676) (w:=(-3473)) t423408_423410 t423410_423412
private theorem t423404_423412 : SumOk 7730305 129361 2780 1345 1436 (-8829) := join (v:=7730305) (i:=129361) (s:=2780) (a:=1345) (n:=768) (m:=668) (z:=(-7032)) (w:=(-1797)) t423404_423408 t423408_423412
private theorem t423397_423412 : SumOk 7730305 129361 2780 1 2780 1 := join (v:=7730305) (i:=129361) (s:=2780) (a:=1) (n:=1344) (m:=1436) (z:=8830) (w:=(-8829)) t423397_423404 t423404_423412
public theorem p16 : SumOk 7730305 129361 2780 1 2780 1 := t423397_423412
private theorem t423412_423413 : SumOk 7729229 129379 2780 1 192 (-106265) := Fast.checkedFast (by decide +kernel)
private theorem t423413_423414 : SumOk 7729229 129379 2780 193 192 112422 := Fast.checkedFast (by decide +kernel)
private theorem t423414_423415 : SumOk 7729229 129379 2780 385 192 73166 := Fast.checkedFast (by decide +kernel)
private theorem t423413_423415 : SumOk 7729229 129379 2780 193 384 185588 := join (v:=7729229) (i:=129379) (s:=2780) (a:=193) (n:=192) (m:=192) (z:=112422) (w:=73166) t423413_423414 t423414_423415
private theorem t423412_423415 : SumOk 7729229 129379 2780 1 576 79323 := join (v:=7729229) (i:=129379) (s:=2780) (a:=1) (n:=192) (m:=384) (z:=(-106265)) (w:=185588) t423412_423413 t423413_423415
private theorem t423415_423416 : SumOk 7729229 129379 2780 577 192 (-77904) := Fast.checkedFast (by decide +kernel)
private theorem t423416_423417 : SumOk 7729229 129379 2780 769 192 36366 := Fast.checkedFast (by decide +kernel)
private theorem t423415_423417 : SumOk 7729229 129379 2780 577 384 (-41538) := join (v:=7729229) (i:=129379) (s:=2780) (a:=577) (n:=192) (m:=192) (z:=(-77904)) (w:=36366) t423415_423416 t423416_423417
private theorem t423417_423418 : SumOk 7729229 129379 2780 961 192 (-51875) := Fast.checkedFast (by decide +kernel)
private theorem t423418_423419 : SumOk 7729229 129379 2780 1153 192 22930 := Fast.checkedFast (by decide +kernel)
private theorem t423417_423419 : SumOk 7729229 129379 2780 961 384 (-28945) := join (v:=7729229) (i:=129379) (s:=2780) (a:=961) (n:=192) (m:=192) (z:=(-51875)) (w:=22930) t423417_423418 t423418_423419
private theorem t423415_423419 : SumOk 7729229 129379 2780 577 768 (-70483) := join (v:=7729229) (i:=129379) (s:=2780) (a:=577) (n:=384) (m:=384) (z:=(-41538)) (w:=(-28945)) t423415_423417 t423417_423419
private theorem t423412_423419 : SumOk 7729229 129379 2780 1 1344 8840 := join (v:=7729229) (i:=129379) (s:=2780) (a:=1) (n:=576) (m:=768) (z:=79323) (w:=(-70483)) t423412_423415 t423415_423419
private theorem t423419_423420 : SumOk 7729229 129379 2780 1345 192 (-1001) := Fast.checkedFast (by decide +kernel)
private theorem t423420_423421 : SumOk 7729229 129379 2780 1537 192 (-13549) := Fast.checkedFast (by decide +kernel)
private theorem t423419_423421 : SumOk 7729229 129379 2780 1345 384 (-14550) := join (v:=7729229) (i:=129379) (s:=2780) (a:=1345) (n:=192) (m:=192) (z:=(-1001)) (w:=(-13549)) t423419_423420 t423420_423421
private theorem t423421_423422 : SumOk 7729229 129379 2780 1729 192 2153 := Fast.checkedFast (by decide +kernel)
private theorem t423422_423423 : SumOk 7729229 129379 2780 1921 192 5377 := Fast.checkedFast (by decide +kernel)
private theorem t423421_423423 : SumOk 7729229 129379 2780 1729 384 7530 := join (v:=7729229) (i:=129379) (s:=2780) (a:=1729) (n:=192) (m:=192) (z:=2153) (w:=5377) t423421_423422 t423422_423423
private theorem t423419_423423 : SumOk 7729229 129379 2780 1345 768 (-7020) := join (v:=7729229) (i:=129379) (s:=2780) (a:=1345) (n:=384) (m:=384) (z:=(-14550)) (w:=7530) t423419_423421 t423421_423423
private theorem t423423_423424 : SumOk 7729229 129379 2780 2113 192 753 := Fast.checkedFast (by decide +kernel)
private theorem t423424_423425 : SumOk 7729229 129379 2780 2305 192 908 := Fast.checkedFast (by decide +kernel)
private theorem t423423_423425 : SumOk 7729229 129379 2780 2113 384 1661 := join (v:=7729229) (i:=129379) (s:=2780) (a:=2113) (n:=192) (m:=192) (z:=753) (w:=908) t423423_423424 t423424_423425
private theorem t423425_423426 : SumOk 7729229 129379 2780 2497 192 (-339) := Fast.checkedFast (by decide +kernel)
private theorem t423426_423427 : SumOk 7729229 129379 2780 2689 92 (-3141) := Fast.checkedFast (by decide +kernel)
private theorem t423425_423427 : SumOk 7729229 129379 2780 2497 284 (-3480) := join (v:=7729229) (i:=129379) (s:=2780) (a:=2497) (n:=192) (m:=92) (z:=(-339)) (w:=(-3141)) t423425_423426 t423426_423427
private theorem t423423_423427 : SumOk 7729229 129379 2780 2113 668 (-1819) := join (v:=7729229) (i:=129379) (s:=2780) (a:=2113) (n:=384) (m:=284) (z:=1661) (w:=(-3480)) t423423_423425 t423425_423427
private theorem t423419_423427 : SumOk 7729229 129379 2780 1345 1436 (-8839) := join (v:=7729229) (i:=129379) (s:=2780) (a:=1345) (n:=768) (m:=668) (z:=(-7020)) (w:=(-1819)) t423419_423423 t423423_423427
private theorem t423412_423427 : SumOk 7729229 129379 2780 1 2780 1 := join (v:=7729229) (i:=129379) (s:=2780) (a:=1) (n:=1344) (m:=1436) (z:=8840) (w:=(-8839)) t423412_423419 t423419_423427
public theorem p17 : SumOk 7729229 129379 2780 1 2780 1 := t423412_423427
private theorem t423427_423428 : SumOk 7727915 129401 2779 1 192 (-106238) := Fast.checkedFast (by decide +kernel)
private theorem t423428_423429 : SumOk 7727915 129401 2779 193 192 112405 := Fast.checkedFast (by decide +kernel)
private theorem t423429_423430 : SumOk 7727915 129401 2779 385 192 73138 := Fast.checkedFast (by decide +kernel)
private theorem t423428_423430 : SumOk 7727915 129401 2779 193 384 185543 := join (v:=7727915) (i:=129401) (s:=2779) (a:=193) (n:=192) (m:=192) (z:=112405) (w:=73138) t423428_423429 t423429_423430
private theorem t423427_423430 : SumOk 7727915 129401 2779 1 576 79305 := join (v:=7727915) (i:=129401) (s:=2779) (a:=1) (n:=192) (m:=384) (z:=(-106238)) (w:=185543) t423427_423428 t423428_423430
private theorem t423430_423431 : SumOk 7727915 129401 2779 577 192 (-77887) := Fast.checkedFast (by decide +kernel)
private theorem t423431_423432 : SumOk 7727915 129401 2779 769 192 36370 := Fast.checkedFast (by decide +kernel)
private theorem t423430_423432 : SumOk 7727915 129401 2779 577 384 (-41517) := join (v:=7727915) (i:=129401) (s:=2779) (a:=577) (n:=192) (m:=192) (z:=(-77887)) (w:=36370) t423430_423431 t423431_423432
private theorem t423432_423433 : SumOk 7727915 129401 2779 961 192 (-51869) := Fast.checkedFast (by decide +kernel)
private theorem t423433_423434 : SumOk 7727915 129401 2779 1153 192 22931 := Fast.checkedFast (by decide +kernel)
private theorem t423432_423434 : SumOk 7727915 129401 2779 961 384 (-28938) := join (v:=7727915) (i:=129401) (s:=2779) (a:=961) (n:=192) (m:=192) (z:=(-51869)) (w:=22931) t423432_423433 t423433_423434
private theorem t423430_423434 : SumOk 7727915 129401 2779 577 768 (-70455) := join (v:=7727915) (i:=129401) (s:=2779) (a:=577) (n:=384) (m:=384) (z:=(-41517)) (w:=(-28938)) t423430_423432 t423432_423434
private theorem t423427_423434 : SumOk 7727915 129401 2779 1 1344 8850 := join (v:=7727915) (i:=129401) (s:=2779) (a:=1) (n:=576) (m:=768) (z:=79305) (w:=(-70455)) t423427_423430 t423430_423434
private theorem t423434_423435 : SumOk 7727915 129401 2779 1345 192 (-1013) := Fast.checkedFast (by decide +kernel)
private theorem t423435_423436 : SumOk 7727915 129401 2779 1537 192 (-13559) := Fast.checkedFast (by decide +kernel)
private theorem t423434_423436 : SumOk 7727915 129401 2779 1345 384 (-14572) := join (v:=7727915) (i:=129401) (s:=2779) (a:=1345) (n:=192) (m:=192) (z:=(-1013)) (w:=(-13559)) t423434_423435 t423435_423436
private theorem t423436_423437 : SumOk 7727915 129401 2779 1729 192 2150 := Fast.checkedFast (by decide +kernel)
private theorem t423437_423438 : SumOk 7727915 129401 2779 1921 192 5385 := Fast.checkedFast (by decide +kernel)
private theorem t423436_423438 : SumOk 7727915 129401 2779 1729 384 7535 := join (v:=7727915) (i:=129401) (s:=2779) (a:=1729) (n:=192) (m:=192) (z:=2150) (w:=5385) t423436_423437 t423437_423438
private theorem t423434_423438 : SumOk 7727915 129401 2779 1345 768 (-7037) := join (v:=7727915) (i:=129401) (s:=2779) (a:=1345) (n:=384) (m:=384) (z:=(-14572)) (w:=7535) t423434_423436 t423436_423438
private theorem t423438_423439 : SumOk 7727915 129401 2779 2113 192 756 := Fast.checkedFast (by decide +kernel)
private theorem t423439_423440 : SumOk 7727915 129401 2779 2305 192 911 := Fast.checkedFast (by decide +kernel)
private theorem t423438_423440 : SumOk 7727915 129401 2779 2113 384 1667 := join (v:=7727915) (i:=129401) (s:=2779) (a:=2113) (n:=192) (m:=192) (z:=756) (w:=911) t423438_423439 t423439_423440
private theorem t423440_423441 : SumOk 7727915 129401 2779 2497 192 (-353) := Fast.checkedFast (by decide +kernel)
private theorem t423441_423442 : SumOk 7727915 129401 2779 2689 91 (-3126) := Fast.checkedFast (by decide +kernel)
private theorem t423440_423442 : SumOk 7727915 129401 2779 2497 283 (-3479) := join (v:=7727915) (i:=129401) (s:=2779) (a:=2497) (n:=192) (m:=91) (z:=(-353)) (w:=(-3126)) t423440_423441 t423441_423442
private theorem t423438_423442 : SumOk 7727915 129401 2779 2113 667 (-1812) := join (v:=7727915) (i:=129401) (s:=2779) (a:=2113) (n:=384) (m:=283) (z:=1667) (w:=(-3479)) t423438_423440 t423440_423442
private theorem t423434_423442 : SumOk 7727915 129401 2779 1345 1435 (-8849) := join (v:=7727915) (i:=129401) (s:=2779) (a:=1345) (n:=768) (m:=667) (z:=(-7037)) (w:=(-1812)) t423434_423438 t423438_423442
private theorem t423427_423442 : SumOk 7727915 129401 2779 1 2779 1 := join (v:=7727915) (i:=129401) (s:=2779) (a:=1) (n:=1344) (m:=1435) (z:=8850) (w:=(-8849)) t423427_423434 t423434_423442
public theorem p18 : SumOk 7727915 129401 2779 1 2779 1 := t423427_423442
private theorem t423442_423443 : SumOk 7727796 129403 2779 1 192 (-106249) := Fast.checkedFast (by decide +kernel)
private theorem t423443_423444 : SumOk 7727796 129403 2779 193 192 112412 := Fast.checkedFast (by decide +kernel)
private theorem t423444_423445 : SumOk 7727796 129403 2779 385 192 73147 := Fast.checkedFast (by decide +kernel)
private theorem t423443_423445 : SumOk 7727796 129403 2779 193 384 185559 := join (v:=7727796) (i:=129403) (s:=2779) (a:=193) (n:=192) (m:=192) (z:=112412) (w:=73147) t423443_423444 t423444_423445
private theorem t423442_423445 : SumOk 7727796 129403 2779 1 576 79310 := join (v:=7727796) (i:=129403) (s:=2779) (a:=1) (n:=192) (m:=384) (z:=(-106249)) (w:=185559) t423442_423443 t423443_423445
private theorem t423445_423446 : SumOk 7727796 129403 2779 577 192 (-77891) := Fast.checkedFast (by decide +kernel)
private theorem t423446_423447 : SumOk 7727796 129403 2779 769 192 36371 := Fast.checkedFast (by decide +kernel)
private theorem t423445_423447 : SumOk 7727796 129403 2779 577 384 (-41520) := join (v:=7727796) (i:=129403) (s:=2779) (a:=577) (n:=192) (m:=192) (z:=(-77891)) (w:=36371) t423445_423446 t423446_423447
private theorem t423447_423448 : SumOk 7727796 129403 2779 961 192 (-51870) := Fast.checkedFast (by decide +kernel)
private theorem t423448_423449 : SumOk 7727796 129403 2779 1153 192 22932 := Fast.checkedFast (by decide +kernel)
private theorem t423447_423449 : SumOk 7727796 129403 2779 961 384 (-28938) := join (v:=7727796) (i:=129403) (s:=2779) (a:=961) (n:=192) (m:=192) (z:=(-51870)) (w:=22932) t423447_423448 t423448_423449
private theorem t423445_423449 : SumOk 7727796 129403 2779 577 768 (-70458) := join (v:=7727796) (i:=129403) (s:=2779) (a:=577) (n:=384) (m:=384) (z:=(-41520)) (w:=(-28938)) t423445_423447 t423447_423449
private theorem t423442_423449 : SumOk 7727796 129403 2779 1 1344 8852 := join (v:=7727796) (i:=129403) (s:=2779) (a:=1) (n:=576) (m:=768) (z:=79310) (w:=(-70458)) t423442_423445 t423445_423449
private theorem t423449_423450 : SumOk 7727796 129403 2779 1345 192 (-1015) := Fast.checkedFast (by decide +kernel)
private theorem t423450_423451 : SumOk 7727796 129403 2779 1537 192 (-13560) := Fast.checkedFast (by decide +kernel)
private theorem t423449_423451 : SumOk 7727796 129403 2779 1345 384 (-14575) := join (v:=7727796) (i:=129403) (s:=2779) (a:=1345) (n:=192) (m:=192) (z:=(-1015)) (w:=(-13560)) t423449_423450 t423450_423451
private theorem t423451_423452 : SumOk 7727796 129403 2779 1729 192 2152 := Fast.checkedFast (by decide +kernel)
private theorem t423452_423453 : SumOk 7727796 129403 2779 1921 192 5383 := Fast.checkedFast (by decide +kernel)
private theorem t423451_423453 : SumOk 7727796 129403 2779 1729 384 7535 := join (v:=7727796) (i:=129403) (s:=2779) (a:=1729) (n:=192) (m:=192) (z:=2152) (w:=5383) t423451_423452 t423452_423453
private theorem t423449_423453 : SumOk 7727796 129403 2779 1345 768 (-7040) := join (v:=7727796) (i:=129403) (s:=2779) (a:=1345) (n:=384) (m:=384) (z:=(-14575)) (w:=7535) t423449_423451 t423451_423453
private theorem t423453_423454 : SumOk 7727796 129403 2779 2113 192 756 := Fast.checkedFast (by decide +kernel)
private theorem t423454_423455 : SumOk 7727796 129403 2779 2305 192 912 := Fast.checkedFast (by decide +kernel)
private theorem t423453_423455 : SumOk 7727796 129403 2779 2113 384 1668 := join (v:=7727796) (i:=129403) (s:=2779) (a:=2113) (n:=192) (m:=192) (z:=756) (w:=912) t423453_423454 t423454_423455
private theorem t423455_423456 : SumOk 7727796 129403 2779 2497 192 (-351) := Fast.checkedFast (by decide +kernel)
private theorem t423456_423457 : SumOk 7727796 129403 2779 2689 91 (-3128) := Fast.checkedFast (by decide +kernel)
private theorem t423455_423457 : SumOk 7727796 129403 2779 2497 283 (-3479) := join (v:=7727796) (i:=129403) (s:=2779) (a:=2497) (n:=192) (m:=91) (z:=(-351)) (w:=(-3128)) t423455_423456 t423456_423457
private theorem t423453_423457 : SumOk 7727796 129403 2779 2113 667 (-1811) := join (v:=7727796) (i:=129403) (s:=2779) (a:=2113) (n:=384) (m:=283) (z:=1668) (w:=(-3479)) t423453_423455 t423455_423457
private theorem t423449_423457 : SumOk 7727796 129403 2779 1345 1435 (-8851) := join (v:=7727796) (i:=129403) (s:=2779) (a:=1345) (n:=768) (m:=667) (z:=(-7040)) (w:=(-1811)) t423449_423453 t423453_423457
private theorem t423442_423457 : SumOk 7727796 129403 2779 1 2779 1 := join (v:=7727796) (i:=129403) (s:=2779) (a:=1) (n:=1344) (m:=1435) (z:=8852) (w:=(-8851)) t423442_423449 t423449_423457
public theorem p19 : SumOk 7727796 129403 2779 1 2779 1 := t423442_423457
private theorem t423457_423458 : SumOk 7726840 129419 2779 1 192 (-106247) := Fast.checkedFast (by decide +kernel)
private theorem t423458_423459 : SumOk 7726840 129419 2779 193 192 112388 := Fast.checkedFast (by decide +kernel)
private theorem t423459_423460 : SumOk 7726840 129419 2779 385 192 73135 := Fast.checkedFast (by decide +kernel)
private theorem t423458_423460 : SumOk 7726840 129419 2779 193 384 185523 := join (v:=7726840) (i:=129419) (s:=2779) (a:=193) (n:=192) (m:=192) (z:=112388) (w:=73135) t423458_423459 t423459_423460
private theorem t423457_423460 : SumOk 7726840 129419 2779 1 576 79276 := join (v:=7726840) (i:=129419) (s:=2779) (a:=1) (n:=192) (m:=384) (z:=(-106247)) (w:=185523) t423457_423458 t423458_423460
private theorem t423460_423461 : SumOk 7726840 129419 2779 577 192 (-77877) := Fast.checkedFast (by decide +kernel)
private theorem t423461_423462 : SumOk 7726840 129419 2779 769 192 36355 := Fast.checkedFast (by decide +kernel)
private theorem t423460_423462 : SumOk 7726840 129419 2779 577 384 (-41522) := join (v:=7726840) (i:=129419) (s:=2779) (a:=577) (n:=192) (m:=192) (z:=(-77877)) (w:=36355) t423460_423461 t423461_423462
private theorem t423462_423463 : SumOk 7726840 129419 2779 961 192 (-51844) := Fast.checkedFast (by decide +kernel)
private theorem t423463_423464 : SumOk 7726840 129419 2779 1153 192 22927 := Fast.checkedFast (by decide +kernel)
private theorem t423462_423464 : SumOk 7726840 129419 2779 961 384 (-28917) := join (v:=7726840) (i:=129419) (s:=2779) (a:=961) (n:=192) (m:=192) (z:=(-51844)) (w:=22927) t423462_423463 t423463_423464
private theorem t423460_423464 : SumOk 7726840 129419 2779 577 768 (-70439) := join (v:=7726840) (i:=129419) (s:=2779) (a:=577) (n:=384) (m:=384) (z:=(-41522)) (w:=(-28917)) t423460_423462 t423462_423464
private theorem t423457_423464 : SumOk 7726840 129419 2779 1 1344 8837 := join (v:=7726840) (i:=129419) (s:=2779) (a:=1) (n:=576) (m:=768) (z:=79276) (w:=(-70439)) t423457_423460 t423460_423464
private theorem t423464_423465 : SumOk 7726840 129419 2779 1345 192 (-1012) := Fast.checkedFast (by decide +kernel)
private theorem t423465_423466 : SumOk 7726840 129419 2779 1537 192 (-13545) := Fast.checkedFast (by decide +kernel)
private theorem t423464_423466 : SumOk 7726840 129419 2779 1345 384 (-14557) := join (v:=7726840) (i:=129419) (s:=2779) (a:=1345) (n:=192) (m:=192) (z:=(-1012)) (w:=(-13545)) t423464_423465 t423465_423466
private theorem t423466_423467 : SumOk 7726840 129419 2779 1729 192 2149 := Fast.checkedFast (by decide +kernel)
private theorem t423467_423468 : SumOk 7726840 129419 2779 1921 192 5383 := Fast.checkedFast (by decide +kernel)
private theorem t423466_423468 : SumOk 7726840 129419 2779 1729 384 7532 := join (v:=7726840) (i:=129419) (s:=2779) (a:=1729) (n:=192) (m:=192) (z:=2149) (w:=5383) t423466_423467 t423467_423468
private theorem t423464_423468 : SumOk 7726840 129419 2779 1345 768 (-7025) := join (v:=7726840) (i:=129419) (s:=2779) (a:=1345) (n:=384) (m:=384) (z:=(-14557)) (w:=7532) t423464_423466 t423466_423468
private theorem t423468_423469 : SumOk 7726840 129419 2779 2113 192 760 := Fast.checkedFast (by decide +kernel)
private theorem t423469_423470 : SumOk 7726840 129419 2779 2305 192 905 := Fast.checkedFast (by decide +kernel)
private theorem t423468_423470 : SumOk 7726840 129419 2779 2113 384 1665 := join (v:=7726840) (i:=129419) (s:=2779) (a:=2113) (n:=192) (m:=192) (z:=760) (w:=905) t423468_423469 t423469_423470
private theorem t423470_423471 : SumOk 7726840 129419 2779 2497 192 (-349) := Fast.checkedFast (by decide +kernel)
private theorem t423471_423472 : SumOk 7726840 129419 2779 2689 91 (-3127) := Fast.checkedFast (by decide +kernel)
private theorem t423470_423472 : SumOk 7726840 129419 2779 2497 283 (-3476) := join (v:=7726840) (i:=129419) (s:=2779) (a:=2497) (n:=192) (m:=91) (z:=(-349)) (w:=(-3127)) t423470_423471 t423471_423472
private theorem t423468_423472 : SumOk 7726840 129419 2779 2113 667 (-1811) := join (v:=7726840) (i:=129419) (s:=2779) (a:=2113) (n:=384) (m:=283) (z:=1665) (w:=(-3476)) t423468_423470 t423470_423472
private theorem t423464_423472 : SumOk 7726840 129419 2779 1345 1435 (-8836) := join (v:=7726840) (i:=129419) (s:=2779) (a:=1345) (n:=768) (m:=667) (z:=(-7025)) (w:=(-1811)) t423464_423468 t423468_423472
private theorem t423457_423472 : SumOk 7726840 129419 2779 1 2779 1 := join (v:=7726840) (i:=129419) (s:=2779) (a:=1) (n:=1344) (m:=1435) (z:=8837) (w:=(-8836)) t423457_423464 t423464_423472
public theorem p20 : SumOk 7726840 129419 2779 1 2779 1 := t423457_423472
private theorem t423472_423473 : SumOk 7725646 129439 2779 1 192 (-106250) := Fast.checkedFast (by decide +kernel)
private theorem t423473_423474 : SumOk 7725646 129439 2779 193 192 112364 := Fast.checkedFast (by decide +kernel)
private theorem t423474_423475 : SumOk 7725646 129439 2779 385 192 73142 := Fast.checkedFast (by decide +kernel)
private theorem t423473_423475 : SumOk 7725646 129439 2779 193 384 185506 := join (v:=7725646) (i:=129439) (s:=2779) (a:=193) (n:=192) (m:=192) (z:=112364) (w:=73142) t423473_423474 t423474_423475
private theorem t423472_423475 : SumOk 7725646 129439 2779 1 576 79256 := join (v:=7725646) (i:=129439) (s:=2779) (a:=1) (n:=192) (m:=384) (z:=(-106250)) (w:=185506) t423472_423473 t423473_423475
private theorem t423475_423476 : SumOk 7725646 129439 2779 577 192 (-77861) := Fast.checkedFast (by decide +kernel)
private theorem t423476_423477 : SumOk 7725646 129439 2779 769 192 36347 := Fast.checkedFast (by decide +kernel)
private theorem t423475_423477 : SumOk 7725646 129439 2779 577 384 (-41514) := join (v:=7725646) (i:=129439) (s:=2779) (a:=577) (n:=192) (m:=192) (z:=(-77861)) (w:=36347) t423475_423476 t423476_423477
private theorem t423477_423478 : SumOk 7725646 129439 2779 961 192 (-51841) := Fast.checkedFast (by decide +kernel)
private theorem t423478_423479 : SumOk 7725646 129439 2779 1153 192 22924 := Fast.checkedFast (by decide +kernel)
private theorem t423477_423479 : SumOk 7725646 129439 2779 961 384 (-28917) := join (v:=7725646) (i:=129439) (s:=2779) (a:=961) (n:=192) (m:=192) (z:=(-51841)) (w:=22924) t423477_423478 t423478_423479
private theorem t423475_423479 : SumOk 7725646 129439 2779 577 768 (-70431) := join (v:=7725646) (i:=129439) (s:=2779) (a:=577) (n:=384) (m:=384) (z:=(-41514)) (w:=(-28917)) t423475_423477 t423477_423479
private theorem t423472_423479 : SumOk 7725646 129439 2779 1 1344 8825 := join (v:=7725646) (i:=129439) (s:=2779) (a:=1) (n:=576) (m:=768) (z:=79256) (w:=(-70431)) t423472_423475 t423475_423479
private theorem t423479_423480 : SumOk 7725646 129439 2779 1345 192 (-1004) := Fast.checkedFast (by decide +kernel)
private theorem t423480_423481 : SumOk 7725646 129439 2779 1537 192 (-13541) := Fast.checkedFast (by decide +kernel)
private theorem t423479_423481 : SumOk 7725646 129439 2779 1345 384 (-14545) := join (v:=7725646) (i:=129439) (s:=2779) (a:=1345) (n:=192) (m:=192) (z:=(-1004)) (w:=(-13541)) t423479_423480 t423480_423481
private theorem t423481_423482 : SumOk 7725646 129439 2779 1729 192 2138 := Fast.checkedFast (by decide +kernel)
private theorem t423482_423483 : SumOk 7725646 129439 2779 1921 192 5382 := Fast.checkedFast (by decide +kernel)
private theorem t423481_423483 : SumOk 7725646 129439 2779 1729 384 7520 := join (v:=7725646) (i:=129439) (s:=2779) (a:=1729) (n:=192) (m:=192) (z:=2138) (w:=5382) t423481_423482 t423482_423483
private theorem t423479_423483 : SumOk 7725646 129439 2779 1345 768 (-7025) := join (v:=7725646) (i:=129439) (s:=2779) (a:=1345) (n:=384) (m:=384) (z:=(-14545)) (w:=7520) t423479_423481 t423481_423483
private theorem t423483_423484 : SumOk 7725646 129439 2779 2113 192 782 := Fast.checkedFast (by decide +kernel)
private theorem t423484_423485 : SumOk 7725646 129439 2779 2305 192 906 := Fast.checkedFast (by decide +kernel)
private theorem t423483_423485 : SumOk 7725646 129439 2779 2113 384 1688 := join (v:=7725646) (i:=129439) (s:=2779) (a:=2113) (n:=192) (m:=192) (z:=782) (w:=906) t423483_423484 t423484_423485
private theorem t423485_423486 : SumOk 7725646 129439 2779 2497 192 (-369) := Fast.checkedFast (by decide +kernel)
private theorem t423486_423487 : SumOk 7725646 129439 2779 2689 91 (-3118) := Fast.checkedFast (by decide +kernel)
private theorem t423485_423487 : SumOk 7725646 129439 2779 2497 283 (-3487) := join (v:=7725646) (i:=129439) (s:=2779) (a:=2497) (n:=192) (m:=91) (z:=(-369)) (w:=(-3118)) t423485_423486 t423486_423487
private theorem t423483_423487 : SumOk 7725646 129439 2779 2113 667 (-1799) := join (v:=7725646) (i:=129439) (s:=2779) (a:=2113) (n:=384) (m:=283) (z:=1688) (w:=(-3487)) t423483_423485 t423485_423487
private theorem t423479_423487 : SumOk 7725646 129439 2779 1345 1435 (-8824) := join (v:=7725646) (i:=129439) (s:=2779) (a:=1345) (n:=768) (m:=667) (z:=(-7025)) (w:=(-1799)) t423479_423483 t423483_423487
private theorem t423472_423487 : SumOk 7725646 129439 2779 1 2779 1 := join (v:=7725646) (i:=129439) (s:=2779) (a:=1) (n:=1344) (m:=1435) (z:=8825) (w:=(-8824)) t423472_423479 t423479_423487
public theorem p21 : SumOk 7725646 129439 2779 1 2779 1 := t423472_423487
private theorem t423487_423488 : SumOk 7725408 129443 2779 1 192 (-106253) := Fast.checkedFast (by decide +kernel)
private theorem t423488_423489 : SumOk 7725408 129443 2779 193 192 112346 := Fast.checkedFast (by decide +kernel)
private theorem t423489_423490 : SumOk 7725408 129443 2779 385 192 73145 := Fast.checkedFast (by decide +kernel)
private theorem t423488_423490 : SumOk 7725408 129443 2779 193 384 185491 := join (v:=7725408) (i:=129443) (s:=2779) (a:=193) (n:=192) (m:=192) (z:=112346) (w:=73145) t423488_423489 t423489_423490
private theorem t423487_423490 : SumOk 7725408 129443 2779 1 576 79238 := join (v:=7725408) (i:=129443) (s:=2779) (a:=1) (n:=192) (m:=384) (z:=(-106253)) (w:=185491) t423487_423488 t423488_423490
private theorem t423490_423491 : SumOk 7725408 129443 2779 577 192 (-77855) := Fast.checkedFast (by decide +kernel)
private theorem t423491_423492 : SumOk 7725408 129443 2779 769 192 36347 := Fast.checkedFast (by decide +kernel)
private theorem t423490_423492 : SumOk 7725408 129443 2779 577 384 (-41508) := join (v:=7725408) (i:=129443) (s:=2779) (a:=577) (n:=192) (m:=192) (z:=(-77855)) (w:=36347) t423490_423491 t423491_423492
private theorem t423492_423493 : SumOk 7725408 129443 2779 961 192 (-51839) := Fast.checkedFast (by decide +kernel)
private theorem t423493_423494 : SumOk 7725408 129443 2779 1153 192 22926 := Fast.checkedFast (by decide +kernel)
private theorem t423492_423494 : SumOk 7725408 129443 2779 961 384 (-28913) := join (v:=7725408) (i:=129443) (s:=2779) (a:=961) (n:=192) (m:=192) (z:=(-51839)) (w:=22926) t423492_423493 t423493_423494
private theorem t423490_423494 : SumOk 7725408 129443 2779 577 768 (-70421) := join (v:=7725408) (i:=129443) (s:=2779) (a:=577) (n:=384) (m:=384) (z:=(-41508)) (w:=(-28913)) t423490_423492 t423492_423494
private theorem t423487_423494 : SumOk 7725408 129443 2779 1 1344 8817 := join (v:=7725408) (i:=129443) (s:=2779) (a:=1) (n:=576) (m:=768) (z:=79238) (w:=(-70421)) t423487_423490 t423490_423494
private theorem t423494_423495 : SumOk 7725408 129443 2779 1345 192 (-1005) := Fast.checkedFast (by decide +kernel)
private theorem t423495_423496 : SumOk 7725408 129443 2779 1537 192 (-13552) := Fast.checkedFast (by decide +kernel)
private theorem t423494_423496 : SumOk 7725408 129443 2779 1345 384 (-14557) := join (v:=7725408) (i:=129443) (s:=2779) (a:=1345) (n:=192) (m:=192) (z:=(-1005)) (w:=(-13552)) t423494_423495 t423495_423496
private theorem t423496_423497 : SumOk 7725408 129443 2779 1729 192 2143 := Fast.checkedFast (by decide +kernel)
private theorem t423497_423498 : SumOk 7725408 129443 2779 1921 192 5385 := Fast.checkedFast (by decide +kernel)
private theorem t423496_423498 : SumOk 7725408 129443 2779 1729 384 7528 := join (v:=7725408) (i:=129443) (s:=2779) (a:=1729) (n:=192) (m:=192) (z:=2143) (w:=5385) t423496_423497 t423497_423498
private theorem t423494_423498 : SumOk 7725408 129443 2779 1345 768 (-7029) := join (v:=7725408) (i:=129443) (s:=2779) (a:=1345) (n:=384) (m:=384) (z:=(-14557)) (w:=7528) t423494_423496 t423496_423498
private theorem t423498_423499 : SumOk 7725408 129443 2779 2113 192 787 := Fast.checkedFast (by decide +kernel)
private theorem t423499_423500 : SumOk 7725408 129443 2779 2305 192 904 := Fast.checkedFast (by decide +kernel)
private theorem t423498_423500 : SumOk 7725408 129443 2779 2113 384 1691 := join (v:=7725408) (i:=129443) (s:=2779) (a:=2113) (n:=192) (m:=192) (z:=787) (w:=904) t423498_423499 t423499_423500
private theorem t423500_423501 : SumOk 7725408 129443 2779 2497 192 (-369) := Fast.checkedFast (by decide +kernel)
private theorem t423501_423502 : SumOk 7725408 129443 2779 2689 91 (-3109) := Fast.checkedFast (by decide +kernel)
private theorem t423500_423502 : SumOk 7725408 129443 2779 2497 283 (-3478) := join (v:=7725408) (i:=129443) (s:=2779) (a:=2497) (n:=192) (m:=91) (z:=(-369)) (w:=(-3109)) t423500_423501 t423501_423502
private theorem t423498_423502 : SumOk 7725408 129443 2779 2113 667 (-1787) := join (v:=7725408) (i:=129443) (s:=2779) (a:=2113) (n:=384) (m:=283) (z:=1691) (w:=(-3478)) t423498_423500 t423500_423502
private theorem t423494_423502 : SumOk 7725408 129443 2779 1345 1435 (-8816) := join (v:=7725408) (i:=129443) (s:=2779) (a:=1345) (n:=768) (m:=667) (z:=(-7029)) (w:=(-1787)) t423494_423498 t423498_423502
private theorem t423487_423502 : SumOk 7725408 129443 2779 1 2779 1 := join (v:=7725408) (i:=129443) (s:=2779) (a:=1) (n:=1344) (m:=1435) (z:=8817) (w:=(-8816)) t423487_423494 t423494_423502
public theorem p22 : SumOk 7725408 129443 2779 1 2779 1 := t423487_423502
private theorem t423502_423503 : SumOk 7725050 129449 2779 1 192 (-106224) := Fast.checkedFast (by decide +kernel)
private theorem t423503_423504 : SumOk 7725050 129449 2779 193 192 112340 := Fast.checkedFast (by decide +kernel)
private theorem t423504_423505 : SumOk 7725050 129449 2779 385 192 73119 := Fast.checkedFast (by decide +kernel)
private theorem t423503_423505 : SumOk 7725050 129449 2779 193 384 185459 := join (v:=7725050) (i:=129449) (s:=2779) (a:=193) (n:=192) (m:=192) (z:=112340) (w:=73119) t423503_423504 t423504_423505
private theorem t423502_423505 : SumOk 7725050 129449 2779 1 576 79235 := join (v:=7725050) (i:=129449) (s:=2779) (a:=1) (n:=192) (m:=384) (z:=(-106224)) (w:=185459) t423502_423503 t423503_423505
private theorem t423505_423506 : SumOk 7725050 129449 2779 577 192 (-77860) := Fast.checkedFast (by decide +kernel)
private theorem t423506_423507 : SumOk 7725050 129449 2779 769 192 36343 := Fast.checkedFast (by decide +kernel)
private theorem t423505_423507 : SumOk 7725050 129449 2779 577 384 (-41517) := join (v:=7725050) (i:=129449) (s:=2779) (a:=577) (n:=192) (m:=192) (z:=(-77860)) (w:=36343) t423505_423506 t423506_423507
private theorem t423507_423508 : SumOk 7725050 129449 2779 961 192 (-51829) := Fast.checkedFast (by decide +kernel)
private theorem t423508_423509 : SumOk 7725050 129449 2779 1153 192 22935 := Fast.checkedFast (by decide +kernel)
private theorem t423507_423509 : SumOk 7725050 129449 2779 961 384 (-28894) := join (v:=7725050) (i:=129449) (s:=2779) (a:=961) (n:=192) (m:=192) (z:=(-51829)) (w:=22935) t423507_423508 t423508_423509
private theorem t423505_423509 : SumOk 7725050 129449 2779 577 768 (-70411) := join (v:=7725050) (i:=129449) (s:=2779) (a:=577) (n:=384) (m:=384) (z:=(-41517)) (w:=(-28894)) t423505_423507 t423507_423509
private theorem t423502_423509 : SumOk 7725050 129449 2779 1 1344 8824 := join (v:=7725050) (i:=129449) (s:=2779) (a:=1) (n:=576) (m:=768) (z:=79235) (w:=(-70411)) t423502_423505 t423505_423509
private theorem t423509_423510 : SumOk 7725050 129449 2779 1345 192 (-1008) := Fast.checkedFast (by decide +kernel)
private theorem t423510_423511 : SumOk 7725050 129449 2779 1537 192 (-13552) := Fast.checkedFast (by decide +kernel)
private theorem t423509_423511 : SumOk 7725050 129449 2779 1345 384 (-14560) := join (v:=7725050) (i:=129449) (s:=2779) (a:=1345) (n:=192) (m:=192) (z:=(-1008)) (w:=(-13552)) t423509_423510 t423510_423511
private theorem t423511_423512 : SumOk 7725050 129449 2779 1729 192 2145 := Fast.checkedFast (by decide +kernel)
private theorem t423512_423513 : SumOk 7725050 129449 2779 1921 192 5392 := Fast.checkedFast (by decide +kernel)
private theorem t423511_423513 : SumOk 7725050 129449 2779 1729 384 7537 := join (v:=7725050) (i:=129449) (s:=2779) (a:=1729) (n:=192) (m:=192) (z:=2145) (w:=5392) t423511_423512 t423512_423513
private theorem t423509_423513 : SumOk 7725050 129449 2779 1345 768 (-7023) := join (v:=7725050) (i:=129449) (s:=2779) (a:=1345) (n:=384) (m:=384) (z:=(-14560)) (w:=7537) t423509_423511 t423511_423513
private theorem t423513_423514 : SumOk 7725050 129449 2779 2113 192 778 := Fast.checkedFast (by decide +kernel)
private theorem t423514_423515 : SumOk 7725050 129449 2779 2305 192 898 := Fast.checkedFast (by decide +kernel)
private theorem t423513_423515 : SumOk 7725050 129449 2779 2113 384 1676 := join (v:=7725050) (i:=129449) (s:=2779) (a:=2113) (n:=192) (m:=192) (z:=778) (w:=898) t423513_423514 t423514_423515
private theorem t423515_423516 : SumOk 7725050 129449 2779 2497 192 (-369) := Fast.checkedFast (by decide +kernel)
private theorem t423516_423517 : SumOk 7725050 129449 2779 2689 91 (-3107) := Fast.checkedFast (by decide +kernel)
private theorem t423515_423517 : SumOk 7725050 129449 2779 2497 283 (-3476) := join (v:=7725050) (i:=129449) (s:=2779) (a:=2497) (n:=192) (m:=91) (z:=(-369)) (w:=(-3107)) t423515_423516 t423516_423517
private theorem t423513_423517 : SumOk 7725050 129449 2779 2113 667 (-1800) := join (v:=7725050) (i:=129449) (s:=2779) (a:=2113) (n:=384) (m:=283) (z:=1676) (w:=(-3476)) t423513_423515 t423515_423517
private theorem t423509_423517 : SumOk 7725050 129449 2779 1345 1435 (-8823) := join (v:=7725050) (i:=129449) (s:=2779) (a:=1345) (n:=768) (m:=667) (z:=(-7023)) (w:=(-1800)) t423509_423513 t423513_423517
private theorem t423502_423517 : SumOk 7725050 129449 2779 1 2779 1 := join (v:=7725050) (i:=129449) (s:=2779) (a:=1) (n:=1344) (m:=1435) (z:=8824) (w:=(-8823)) t423502_423509 t423509_423517
public theorem p23 : SumOk 7725050 129449 2779 1 2779 1 := t423502_423517
private theorem t423517_423518 : SumOk 7724572 129457 2779 1 192 (-106209) := Fast.checkedFast (by decide +kernel)
private theorem t423518_423519 : SumOk 7724572 129457 2779 193 192 112334 := Fast.checkedFast (by decide +kernel)
private theorem t423519_423520 : SumOk 7724572 129457 2779 385 192 73109 := Fast.checkedFast (by decide +kernel)
private theorem t423518_423520 : SumOk 7724572 129457 2779 193 384 185443 := join (v:=7724572) (i:=129457) (s:=2779) (a:=193) (n:=192) (m:=192) (z:=112334) (w:=73109) t423518_423519 t423519_423520
private theorem t423517_423520 : SumOk 7724572 129457 2779 1 576 79234 := join (v:=7724572) (i:=129457) (s:=2779) (a:=1) (n:=192) (m:=384) (z:=(-106209)) (w:=185443) t423517_423518 t423518_423520
private theorem t423520_423521 : SumOk 7724572 129457 2779 577 192 (-77857) := Fast.checkedFast (by decide +kernel)
private theorem t423521_423522 : SumOk 7724572 129457 2779 769 192 36351 := Fast.checkedFast (by decide +kernel)
private theorem t423520_423522 : SumOk 7724572 129457 2779 577 384 (-41506) := join (v:=7724572) (i:=129457) (s:=2779) (a:=577) (n:=192) (m:=192) (z:=(-77857)) (w:=36351) t423520_423521 t423521_423522
private theorem t423522_423523 : SumOk 7724572 129457 2779 961 192 (-51837) := Fast.checkedFast (by decide +kernel)
private theorem t423523_423524 : SumOk 7724572 129457 2779 1153 192 22932 := Fast.checkedFast (by decide +kernel)
private theorem t423522_423524 : SumOk 7724572 129457 2779 961 384 (-28905) := join (v:=7724572) (i:=129457) (s:=2779) (a:=961) (n:=192) (m:=192) (z:=(-51837)) (w:=22932) t423522_423523 t423523_423524
private theorem t423520_423524 : SumOk 7724572 129457 2779 577 768 (-70411) := join (v:=7724572) (i:=129457) (s:=2779) (a:=577) (n:=384) (m:=384) (z:=(-41506)) (w:=(-28905)) t423520_423522 t423522_423524
private theorem t423517_423524 : SumOk 7724572 129457 2779 1 1344 8823 := join (v:=7724572) (i:=129457) (s:=2779) (a:=1) (n:=576) (m:=768) (z:=79234) (w:=(-70411)) t423517_423520 t423520_423524
private theorem t423524_423525 : SumOk 7724572 129457 2779 1345 192 (-988) := Fast.checkedFast (by decide +kernel)
private theorem t423525_423526 : SumOk 7724572 129457 2779 1537 192 (-13546) := Fast.checkedFast (by decide +kernel)
private theorem t423524_423526 : SumOk 7724572 129457 2779 1345 384 (-14534) := join (v:=7724572) (i:=129457) (s:=2779) (a:=1345) (n:=192) (m:=192) (z:=(-988)) (w:=(-13546)) t423524_423525 t423525_423526
private theorem t423526_423527 : SumOk 7724572 129457 2779 1729 192 2139 := Fast.checkedFast (by decide +kernel)
private theorem t423527_423528 : SumOk 7724572 129457 2779 1921 192 5389 := Fast.checkedFast (by decide +kernel)
private theorem t423526_423528 : SumOk 7724572 129457 2779 1729 384 7528 := join (v:=7724572) (i:=129457) (s:=2779) (a:=1729) (n:=192) (m:=192) (z:=2139) (w:=5389) t423526_423527 t423527_423528
private theorem t423524_423528 : SumOk 7724572 129457 2779 1345 768 (-7006) := join (v:=7724572) (i:=129457) (s:=2779) (a:=1345) (n:=384) (m:=384) (z:=(-14534)) (w:=7528) t423524_423526 t423526_423528
private theorem t423528_423529 : SumOk 7724572 129457 2779 2113 192 780 := Fast.checkedFast (by decide +kernel)
private theorem t423529_423530 : SumOk 7724572 129457 2779 2305 192 890 := Fast.checkedFast (by decide +kernel)
private theorem t423528_423530 : SumOk 7724572 129457 2779 2113 384 1670 := join (v:=7724572) (i:=129457) (s:=2779) (a:=2113) (n:=192) (m:=192) (z:=780) (w:=890) t423528_423529 t423529_423530
private theorem t423530_423531 : SumOk 7724572 129457 2779 2497 192 (-378) := Fast.checkedFast (by decide +kernel)
private theorem t423531_423532 : SumOk 7724572 129457 2779 2689 91 (-3108) := Fast.checkedFast (by decide +kernel)
private theorem t423530_423532 : SumOk 7724572 129457 2779 2497 283 (-3486) := join (v:=7724572) (i:=129457) (s:=2779) (a:=2497) (n:=192) (m:=91) (z:=(-378)) (w:=(-3108)) t423530_423531 t423531_423532
private theorem t423528_423532 : SumOk 7724572 129457 2779 2113 667 (-1816) := join (v:=7724572) (i:=129457) (s:=2779) (a:=2113) (n:=384) (m:=283) (z:=1670) (w:=(-3486)) t423528_423530 t423530_423532
private theorem t423524_423532 : SumOk 7724572 129457 2779 1345 1435 (-8822) := join (v:=7724572) (i:=129457) (s:=2779) (a:=1345) (n:=768) (m:=667) (z:=(-7006)) (w:=(-1816)) t423524_423528 t423528_423532
private theorem t423517_423532 : SumOk 7724572 129457 2779 1 2779 1 := join (v:=7724572) (i:=129457) (s:=2779) (a:=1) (n:=1344) (m:=1435) (z:=8823) (w:=(-8822)) t423517_423524 t423524_423532
public theorem p24 : SumOk 7724572 129457 2779 1 2779 1 := t423517_423532
private theorem t423532_423533 : SumOk 7724333 129461 2779 1 192 (-106203) := Fast.checkedFast (by decide +kernel)
private theorem t423533_423534 : SumOk 7724333 129461 2779 193 192 112318 := Fast.checkedFast (by decide +kernel)
private theorem t423534_423535 : SumOk 7724333 129461 2779 385 192 73110 := Fast.checkedFast (by decide +kernel)
private theorem t423533_423535 : SumOk 7724333 129461 2779 193 384 185428 := join (v:=7724333) (i:=129461) (s:=2779) (a:=193) (n:=192) (m:=192) (z:=112318) (w:=73110) t423533_423534 t423534_423535
private theorem t423532_423535 : SumOk 7724333 129461 2779 1 576 79225 := join (v:=7724333) (i:=129461) (s:=2779) (a:=1) (n:=192) (m:=384) (z:=(-106203)) (w:=185428) t423532_423533 t423533_423535
private theorem t423535_423536 : SumOk 7724333 129461 2779 577 192 (-77852) := Fast.checkedFast (by decide +kernel)
private theorem t423536_423537 : SumOk 7724333 129461 2779 769 192 36348 := Fast.checkedFast (by decide +kernel)
private theorem t423535_423537 : SumOk 7724333 129461 2779 577 384 (-41504) := join (v:=7724333) (i:=129461) (s:=2779) (a:=577) (n:=192) (m:=192) (z:=(-77852)) (w:=36348) t423535_423536 t423536_423537
private theorem t423537_423538 : SumOk 7724333 129461 2779 961 192 (-51844) := Fast.checkedFast (by decide +kernel)
private theorem t423538_423539 : SumOk 7724333 129461 2779 1153 192 22931 := Fast.checkedFast (by decide +kernel)
private theorem t423537_423539 : SumOk 7724333 129461 2779 961 384 (-28913) := join (v:=7724333) (i:=129461) (s:=2779) (a:=961) (n:=192) (m:=192) (z:=(-51844)) (w:=22931) t423537_423538 t423538_423539
private theorem t423535_423539 : SumOk 7724333 129461 2779 577 768 (-70417) := join (v:=7724333) (i:=129461) (s:=2779) (a:=577) (n:=384) (m:=384) (z:=(-41504)) (w:=(-28913)) t423535_423537 t423537_423539
private theorem t423532_423539 : SumOk 7724333 129461 2779 1 1344 8808 := join (v:=7724333) (i:=129461) (s:=2779) (a:=1) (n:=576) (m:=768) (z:=79225) (w:=(-70417)) t423532_423535 t423535_423539
private theorem t423539_423540 : SumOk 7724333 129461 2779 1345 192 (-989) := Fast.checkedFast (by decide +kernel)
private theorem t423540_423541 : SumOk 7724333 129461 2779 1537 192 (-13546) := Fast.checkedFast (by decide +kernel)
private theorem t423539_423541 : SumOk 7724333 129461 2779 1345 384 (-14535) := join (v:=7724333) (i:=129461) (s:=2779) (a:=1345) (n:=192) (m:=192) (z:=(-989)) (w:=(-13546)) t423539_423540 t423540_423541
private theorem t423541_423542 : SumOk 7724333 129461 2779 1729 192 2141 := Fast.checkedFast (by decide +kernel)
private theorem t423542_423543 : SumOk 7724333 129461 2779 1921 192 5387 := Fast.checkedFast (by decide +kernel)
private theorem t423541_423543 : SumOk 7724333 129461 2779 1729 384 7528 := join (v:=7724333) (i:=129461) (s:=2779) (a:=1729) (n:=192) (m:=192) (z:=2141) (w:=5387) t423541_423542 t423542_423543
private theorem t423539_423543 : SumOk 7724333 129461 2779 1345 768 (-7007) := join (v:=7724333) (i:=129461) (s:=2779) (a:=1345) (n:=384) (m:=384) (z:=(-14535)) (w:=7528) t423539_423541 t423541_423543
private theorem t423543_423544 : SumOk 7724333 129461 2779 2113 192 783 := Fast.checkedFast (by decide +kernel)
private theorem t423544_423545 : SumOk 7724333 129461 2779 2305 192 892 := Fast.checkedFast (by decide +kernel)
private theorem t423543_423545 : SumOk 7724333 129461 2779 2113 384 1675 := join (v:=7724333) (i:=129461) (s:=2779) (a:=2113) (n:=192) (m:=192) (z:=783) (w:=892) t423543_423544 t423544_423545
private theorem t423545_423546 : SumOk 7724333 129461 2779 2497 192 (-365) := Fast.checkedFast (by decide +kernel)
private theorem t423546_423547 : SumOk 7724333 129461 2779 2689 91 (-3110) := Fast.checkedFast (by decide +kernel)
private theorem t423545_423547 : SumOk 7724333 129461 2779 2497 283 (-3475) := join (v:=7724333) (i:=129461) (s:=2779) (a:=2497) (n:=192) (m:=91) (z:=(-365)) (w:=(-3110)) t423545_423546 t423546_423547
private theorem t423543_423547 : SumOk 7724333 129461 2779 2113 667 (-1800) := join (v:=7724333) (i:=129461) (s:=2779) (a:=2113) (n:=384) (m:=283) (z:=1675) (w:=(-3475)) t423543_423545 t423545_423547
private theorem t423539_423547 : SumOk 7724333 129461 2779 1345 1435 (-8807) := join (v:=7724333) (i:=129461) (s:=2779) (a:=1345) (n:=768) (m:=667) (z:=(-7007)) (w:=(-1800)) t423539_423543 t423543_423547
private theorem t423532_423547 : SumOk 7724333 129461 2779 1 2779 1 := join (v:=7724333) (i:=129461) (s:=2779) (a:=1) (n:=1344) (m:=1435) (z:=8808) (w:=(-8807)) t423532_423539 t423539_423547
public theorem p25 : SumOk 7724333 129461 2779 1 2779 1 := t423532_423547
private theorem t423547_423548 : SumOk 7723856 129469 2779 1 192 (-106223) := Fast.checkedFast (by decide +kernel)
private theorem t423548_423549 : SumOk 7723856 129469 2779 193 192 112325 := Fast.checkedFast (by decide +kernel)
private theorem t423547_423549 : SumOk 7723856 129469 2779 1 384 6102 := join (v:=7723856) (i:=129469) (s:=2779) (a:=1) (n:=192) (m:=192) (z:=(-106223)) (w:=112325) t423547_423548 t423548_423549
private theorem t423549_423550 : SumOk 7723856 129469 2779 385 192 73121 := Fast.checkedFast (by decide +kernel)
private theorem t423550_423551 : SumOk 7723856 129469 2779 577 192 (-77838) := Fast.checkedFast (by decide +kernel)
private theorem t423551_423552 : SumOk 7723856 129469 2779 769 192 36345 := Fast.checkedFast (by decide +kernel)
private theorem t423550_423552 : SumOk 7723856 129469 2779 577 384 (-41493) := join (v:=7723856) (i:=129469) (s:=2779) (a:=577) (n:=192) (m:=192) (z:=(-77838)) (w:=36345) t423550_423551 t423551_423552
private theorem t423549_423552 : SumOk 7723856 129469 2779 385 576 31628 := join (v:=7723856) (i:=129469) (s:=2779) (a:=385) (n:=192) (m:=384) (z:=73121) (w:=(-41493)) t423549_423550 t423550_423552
private theorem t423547_423552 : SumOk 7723856 129469 2779 1 960 37730 := join (v:=7723856) (i:=129469) (s:=2779) (a:=1) (n:=384) (m:=576) (z:=6102) (w:=31628) t423547_423549 t423549_423552
public theorem p26 : SumOk 7723856 129469 2779 1 960 37730 := t423547_423552
end ButheNumeric.SparseBlock1102
