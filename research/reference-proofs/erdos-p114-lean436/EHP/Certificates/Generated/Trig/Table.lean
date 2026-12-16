module

public import EHP.Certificates.Generated.Trig.Chunk31

@[expose] public section

open Inclusion

namespace EHP.TrigTable

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def entry : ℕ → Interval Dyadic × Interval Dyadic
  | 0 => entry000
  | 1 => entry001
  | 2 => entry002
  | 3 => entry003
  | 4 => entry004
  | 5 => entry005
  | 6 => entry006
  | 7 => entry007
  | 8 => entry008
  | 9 => entry009
  | 10 => entry010
  | 11 => entry011
  | 12 => entry012
  | 13 => entry013
  | 14 => entry014
  | 15 => entry015
  | 16 => entry016
  | 17 => entry017
  | 18 => entry018
  | 19 => entry019
  | 20 => entry020
  | 21 => entry021
  | 22 => entry022
  | 23 => entry023
  | 24 => entry024
  | 25 => entry025
  | 26 => entry026
  | 27 => entry027
  | 28 => entry028
  | 29 => entry029
  | 30 => entry030
  | 31 => entry031
  | 32 => entry032
  | 33 => entry033
  | 34 => entry034
  | 35 => entry035
  | 36 => entry036
  | 37 => entry037
  | 38 => entry038
  | 39 => entry039
  | 40 => entry040
  | 41 => entry041
  | 42 => entry042
  | 43 => entry043
  | 44 => entry044
  | 45 => entry045
  | 46 => entry046
  | 47 => entry047
  | 48 => entry048
  | 49 => entry049
  | 50 => entry050
  | 51 => entry051
  | 52 => entry052
  | 53 => entry053
  | 54 => entry054
  | 55 => entry055
  | 56 => entry056
  | 57 => entry057
  | 58 => entry058
  | 59 => entry059
  | 60 => entry060
  | 61 => entry061
  | 62 => entry062
  | 63 => entry063
  | 64 => entry064
  | 65 => entry065
  | 66 => entry066
  | 67 => entry067
  | 68 => entry068
  | 69 => entry069
  | 70 => entry070
  | 71 => entry071
  | 72 => entry072
  | 73 => entry073
  | 74 => entry074
  | 75 => entry075
  | 76 => entry076
  | 77 => entry077
  | 78 => entry078
  | 79 => entry079
  | 80 => entry080
  | 81 => entry081
  | 82 => entry082
  | 83 => entry083
  | 84 => entry084
  | 85 => entry085
  | 86 => entry086
  | 87 => entry087
  | 88 => entry088
  | 89 => entry089
  | 90 => entry090
  | 91 => entry091
  | 92 => entry092
  | 93 => entry093
  | 94 => entry094
  | 95 => entry095
  | 96 => entry096
  | 97 => entry097
  | 98 => entry098
  | 99 => entry099
  | 100 => entry100
  | 101 => entry101
  | 102 => entry102
  | 103 => entry103
  | 104 => entry104
  | 105 => entry105
  | 106 => entry106
  | 107 => entry107
  | 108 => entry108
  | 109 => entry109
  | 110 => entry110
  | 111 => entry111
  | 112 => entry112
  | 113 => entry113
  | 114 => entry114
  | 115 => entry115
  | 116 => entry116
  | 117 => entry117
  | 118 => entry118
  | 119 => entry119
  | 120 => entry120
  | 121 => entry121
  | 122 => entry122
  | 123 => entry123
  | 124 => entry124
  | 125 => entry125
  | 126 => entry126
  | 127 => entry127
  | 128 => entry128
  | 129 => entry129
  | 130 => entry130
  | 131 => entry131
  | 132 => entry132
  | 133 => entry133
  | 134 => entry134
  | 135 => entry135
  | 136 => entry136
  | 137 => entry137
  | 138 => entry138
  | 139 => entry139
  | 140 => entry140
  | 141 => entry141
  | 142 => entry142
  | 143 => entry143
  | 144 => entry144
  | 145 => entry145
  | 146 => entry146
  | 147 => entry147
  | 148 => entry148
  | 149 => entry149
  | 150 => entry150
  | 151 => entry151
  | 152 => entry152
  | 153 => entry153
  | 154 => entry154
  | 155 => entry155
  | 156 => entry156
  | 157 => entry157
  | 158 => entry158
  | 159 => entry159
  | 160 => entry160
  | 161 => entry161
  | 162 => entry162
  | 163 => entry163
  | 164 => entry164
  | 165 => entry165
  | 166 => entry166
  | 167 => entry167
  | 168 => entry168
  | 169 => entry169
  | 170 => entry170
  | 171 => entry171
  | 172 => entry172
  | 173 => entry173
  | 174 => entry174
  | 175 => entry175
  | 176 => entry176
  | 177 => entry177
  | 178 => entry178
  | 179 => entry179
  | 180 => entry180
  | 181 => entry181
  | 182 => entry182
  | 183 => entry183
  | 184 => entry184
  | 185 => entry185
  | 186 => entry186
  | 187 => entry187
  | 188 => entry188
  | 189 => entry189
  | 190 => entry190
  | 191 => entry191
  | 192 => entry192
  | 193 => entry193
  | 194 => entry194
  | 195 => entry195
  | 196 => entry196
  | 197 => entry197
  | 198 => entry198
  | 199 => entry199
  | 200 => entry200
  | 201 => entry201
  | 202 => entry202
  | 203 => entry203
  | 204 => entry204
  | 205 => entry205
  | 206 => entry206
  | 207 => entry207
  | 208 => entry208
  | 209 => entry209
  | 210 => entry210
  | 211 => entry211
  | 212 => entry212
  | 213 => entry213
  | 214 => entry214
  | 215 => entry215
  | 216 => entry216
  | 217 => entry217
  | 218 => entry218
  | 219 => entry219
  | 220 => entry220
  | 221 => entry221
  | 222 => entry222
  | 223 => entry223
  | 224 => entry224
  | 225 => entry225
  | 226 => entry226
  | 227 => entry227
  | 228 => entry228
  | 229 => entry229
  | 230 => entry230
  | 231 => entry231
  | 232 => entry232
  | 233 => entry233
  | 234 => entry234
  | 235 => entry235
  | 236 => entry236
  | 237 => entry237
  | 238 => entry238
  | 239 => entry239
  | 240 => entry240
  | 241 => entry241
  | 242 => entry242
  | 243 => entry243
  | 244 => entry244
  | 245 => entry245
  | 246 => entry246
  | 247 => entry247
  | 248 => entry248
  | 249 => entry249
  | 250 => entry250
  | 251 => entry251
  | 252 => entry252
  | 253 => entry253
  | 254 => entry254
  | 255 => entry255
  | 256 => entry256
  | 257 => entry257
  | 258 => entry258
  | 259 => entry259
  | 260 => entry260
  | 261 => entry261
  | 262 => entry262
  | 263 => entry263
  | 264 => entry264
  | 265 => entry265
  | 266 => entry266
  | 267 => entry267
  | 268 => entry268
  | 269 => entry269
  | 270 => entry270
  | 271 => entry271
  | 272 => entry272
  | 273 => entry273
  | 274 => entry274
  | 275 => entry275
  | 276 => entry276
  | 277 => entry277
  | 278 => entry278
  | 279 => entry279
  | 280 => entry280
  | 281 => entry281
  | 282 => entry282
  | 283 => entry283
  | 284 => entry284
  | 285 => entry285
  | 286 => entry286
  | 287 => entry287
  | 288 => entry288
  | 289 => entry289
  | 290 => entry290
  | 291 => entry291
  | 292 => entry292
  | 293 => entry293
  | 294 => entry294
  | 295 => entry295
  | 296 => entry296
  | 297 => entry297
  | 298 => entry298
  | 299 => entry299
  | 300 => entry300
  | 301 => entry301
  | 302 => entry302
  | 303 => entry303
  | 304 => entry304
  | 305 => entry305
  | 306 => entry306
  | 307 => entry307
  | 308 => entry308
  | 309 => entry309
  | 310 => entry310
  | 311 => entry311
  | 312 => entry312
  | 313 => entry313
  | 314 => entry314
  | 315 => entry315
  | 316 => entry316
  | 317 => entry317
  | 318 => entry318
  | 319 => entry319
  | 320 => entry320
  | 321 => entry321
  | 322 => entry322
  | 323 => entry323
  | 324 => entry324
  | 325 => entry325
  | 326 => entry326
  | 327 => entry327
  | 328 => entry328
  | 329 => entry329
  | 330 => entry330
  | 331 => entry331
  | 332 => entry332
  | 333 => entry333
  | 334 => entry334
  | 335 => entry335
  | 336 => entry336
  | 337 => entry337
  | 338 => entry338
  | 339 => entry339
  | 340 => entry340
  | 341 => entry341
  | 342 => entry342
  | 343 => entry343
  | 344 => entry344
  | 345 => entry345
  | 346 => entry346
  | 347 => entry347
  | 348 => entry348
  | 349 => entry349
  | 350 => entry350
  | 351 => entry351
  | 352 => entry352
  | 353 => entry353
  | 354 => entry354
  | 355 => entry355
  | 356 => entry356
  | 357 => entry357
  | 358 => entry358
  | 359 => entry359
  | 360 => entry360
  | 361 => entry361
  | 362 => entry362
  | 363 => entry363
  | 364 => entry364
  | 365 => entry365
  | 366 => entry366
  | 367 => entry367
  | 368 => entry368
  | 369 => entry369
  | 370 => entry370
  | 371 => entry371
  | 372 => entry372
  | 373 => entry373
  | 374 => entry374
  | 375 => entry375
  | 376 => entry376
  | 377 => entry377
  | 378 => entry378
  | 379 => entry379
  | 380 => entry380
  | 381 => entry381
  | 382 => entry382
  | 383 => entry383
  | 384 => entry384
  | 385 => entry385
  | 386 => entry386
  | 387 => entry387
  | 388 => entry388
  | 389 => entry389
  | 390 => entry390
  | 391 => entry391
  | 392 => entry392
  | 393 => entry393
  | 394 => entry394
  | 395 => entry395
  | 396 => entry396
  | 397 => entry397
  | 398 => entry398
  | 399 => entry399
  | 400 => entry400
  | 401 => entry401
  | 402 => entry402
  | 403 => entry403
  | 404 => entry404
  | 405 => entry405
  | 406 => entry406
  | 407 => entry407
  | 408 => entry408
  | 409 => entry409
  | 410 => entry410
  | 411 => entry411
  | 412 => entry412
  | 413 => entry413
  | 414 => entry414
  | 415 => entry415
  | 416 => entry416
  | 417 => entry417
  | 418 => entry418
  | 419 => entry419
  | 420 => entry420
  | 421 => entry421
  | 422 => entry422
  | 423 => entry423
  | 424 => entry424
  | 425 => entry425
  | 426 => entry426
  | 427 => entry427
  | 428 => entry428
  | 429 => entry429
  | 430 => entry430
  | 431 => entry431
  | 432 => entry432
  | 433 => entry433
  | 434 => entry434
  | 435 => entry435
  | 436 => entry436
  | 437 => entry437
  | 438 => entry438
  | 439 => entry439
  | 440 => entry440
  | 441 => entry441
  | 442 => entry442
  | 443 => entry443
  | 444 => entry444
  | 445 => entry445
  | 446 => entry446
  | 447 => entry447
  | 448 => entry448
  | 449 => entry449
  | 450 => entry450
  | 451 => entry451
  | 452 => entry452
  | 453 => entry453
  | 454 => entry454
  | 455 => entry455
  | 456 => entry456
  | 457 => entry457
  | 458 => entry458
  | 459 => entry459
  | 460 => entry460
  | 461 => entry461
  | 462 => entry462
  | 463 => entry463
  | 464 => entry464
  | 465 => entry465
  | 466 => entry466
  | 467 => entry467
  | 468 => entry468
  | 469 => entry469
  | 470 => entry470
  | 471 => entry471
  | 472 => entry472
  | 473 => entry473
  | 474 => entry474
  | 475 => entry475
  | 476 => entry476
  | 477 => entry477
  | 478 => entry478
  | 479 => entry479
  | 480 => entry480
  | 481 => entry481
  | 482 => entry482
  | 483 => entry483
  | 484 => entry484
  | 485 => entry485
  | 486 => entry486
  | 487 => entry487
  | 488 => entry488
  | 489 => entry489
  | 490 => entry490
  | 491 => entry491
  | 492 => entry492
  | 493 => entry493
  | 494 => entry494
  | 495 => entry495
  | 496 => entry496
  | 497 => entry497
  | 498 => entry498
  | 499 => entry499
  | 500 => entry500
  | 501 => entry501
  | 502 => entry502
  | 503 => entry503
  | 504 => entry504
  | 505 => entry505
  | 506 => entry506
  | 507 => entry507
  | 508 => entry508
  | 509 => entry509
  | 510 => entry510
  | 511 => entry511
  | _ => entry000

theorem valid (k : ℕ) (hk : k < 512) : TrigWitnessValid k (entry k) := by
  interval_cases k
  · exact valid000
  · exact valid001
  · exact valid002
  · exact valid003
  · exact valid004
  · exact valid005
  · exact valid006
  · exact valid007
  · exact valid008
  · exact valid009
  · exact valid010
  · exact valid011
  · exact valid012
  · exact valid013
  · exact valid014
  · exact valid015
  · exact valid016
  · exact valid017
  · exact valid018
  · exact valid019
  · exact valid020
  · exact valid021
  · exact valid022
  · exact valid023
  · exact valid024
  · exact valid025
  · exact valid026
  · exact valid027
  · exact valid028
  · exact valid029
  · exact valid030
  · exact valid031
  · exact valid032
  · exact valid033
  · exact valid034
  · exact valid035
  · exact valid036
  · exact valid037
  · exact valid038
  · exact valid039
  · exact valid040
  · exact valid041
  · exact valid042
  · exact valid043
  · exact valid044
  · exact valid045
  · exact valid046
  · exact valid047
  · exact valid048
  · exact valid049
  · exact valid050
  · exact valid051
  · exact valid052
  · exact valid053
  · exact valid054
  · exact valid055
  · exact valid056
  · exact valid057
  · exact valid058
  · exact valid059
  · exact valid060
  · exact valid061
  · exact valid062
  · exact valid063
  · exact valid064
  · exact valid065
  · exact valid066
  · exact valid067
  · exact valid068
  · exact valid069
  · exact valid070
  · exact valid071
  · exact valid072
  · exact valid073
  · exact valid074
  · exact valid075
  · exact valid076
  · exact valid077
  · exact valid078
  · exact valid079
  · exact valid080
  · exact valid081
  · exact valid082
  · exact valid083
  · exact valid084
  · exact valid085
  · exact valid086
  · exact valid087
  · exact valid088
  · exact valid089
  · exact valid090
  · exact valid091
  · exact valid092
  · exact valid093
  · exact valid094
  · exact valid095
  · exact valid096
  · exact valid097
  · exact valid098
  · exact valid099
  · exact valid100
  · exact valid101
  · exact valid102
  · exact valid103
  · exact valid104
  · exact valid105
  · exact valid106
  · exact valid107
  · exact valid108
  · exact valid109
  · exact valid110
  · exact valid111
  · exact valid112
  · exact valid113
  · exact valid114
  · exact valid115
  · exact valid116
  · exact valid117
  · exact valid118
  · exact valid119
  · exact valid120
  · exact valid121
  · exact valid122
  · exact valid123
  · exact valid124
  · exact valid125
  · exact valid126
  · exact valid127
  · exact valid128
  · exact valid129
  · exact valid130
  · exact valid131
  · exact valid132
  · exact valid133
  · exact valid134
  · exact valid135
  · exact valid136
  · exact valid137
  · exact valid138
  · exact valid139
  · exact valid140
  · exact valid141
  · exact valid142
  · exact valid143
  · exact valid144
  · exact valid145
  · exact valid146
  · exact valid147
  · exact valid148
  · exact valid149
  · exact valid150
  · exact valid151
  · exact valid152
  · exact valid153
  · exact valid154
  · exact valid155
  · exact valid156
  · exact valid157
  · exact valid158
  · exact valid159
  · exact valid160
  · exact valid161
  · exact valid162
  · exact valid163
  · exact valid164
  · exact valid165
  · exact valid166
  · exact valid167
  · exact valid168
  · exact valid169
  · exact valid170
  · exact valid171
  · exact valid172
  · exact valid173
  · exact valid174
  · exact valid175
  · exact valid176
  · exact valid177
  · exact valid178
  · exact valid179
  · exact valid180
  · exact valid181
  · exact valid182
  · exact valid183
  · exact valid184
  · exact valid185
  · exact valid186
  · exact valid187
  · exact valid188
  · exact valid189
  · exact valid190
  · exact valid191
  · exact valid192
  · exact valid193
  · exact valid194
  · exact valid195
  · exact valid196
  · exact valid197
  · exact valid198
  · exact valid199
  · exact valid200
  · exact valid201
  · exact valid202
  · exact valid203
  · exact valid204
  · exact valid205
  · exact valid206
  · exact valid207
  · exact valid208
  · exact valid209
  · exact valid210
  · exact valid211
  · exact valid212
  · exact valid213
  · exact valid214
  · exact valid215
  · exact valid216
  · exact valid217
  · exact valid218
  · exact valid219
  · exact valid220
  · exact valid221
  · exact valid222
  · exact valid223
  · exact valid224
  · exact valid225
  · exact valid226
  · exact valid227
  · exact valid228
  · exact valid229
  · exact valid230
  · exact valid231
  · exact valid232
  · exact valid233
  · exact valid234
  · exact valid235
  · exact valid236
  · exact valid237
  · exact valid238
  · exact valid239
  · exact valid240
  · exact valid241
  · exact valid242
  · exact valid243
  · exact valid244
  · exact valid245
  · exact valid246
  · exact valid247
  · exact valid248
  · exact valid249
  · exact valid250
  · exact valid251
  · exact valid252
  · exact valid253
  · exact valid254
  · exact valid255
  · exact valid256
  · exact valid257
  · exact valid258
  · exact valid259
  · exact valid260
  · exact valid261
  · exact valid262
  · exact valid263
  · exact valid264
  · exact valid265
  · exact valid266
  · exact valid267
  · exact valid268
  · exact valid269
  · exact valid270
  · exact valid271
  · exact valid272
  · exact valid273
  · exact valid274
  · exact valid275
  · exact valid276
  · exact valid277
  · exact valid278
  · exact valid279
  · exact valid280
  · exact valid281
  · exact valid282
  · exact valid283
  · exact valid284
  · exact valid285
  · exact valid286
  · exact valid287
  · exact valid288
  · exact valid289
  · exact valid290
  · exact valid291
  · exact valid292
  · exact valid293
  · exact valid294
  · exact valid295
  · exact valid296
  · exact valid297
  · exact valid298
  · exact valid299
  · exact valid300
  · exact valid301
  · exact valid302
  · exact valid303
  · exact valid304
  · exact valid305
  · exact valid306
  · exact valid307
  · exact valid308
  · exact valid309
  · exact valid310
  · exact valid311
  · exact valid312
  · exact valid313
  · exact valid314
  · exact valid315
  · exact valid316
  · exact valid317
  · exact valid318
  · exact valid319
  · exact valid320
  · exact valid321
  · exact valid322
  · exact valid323
  · exact valid324
  · exact valid325
  · exact valid326
  · exact valid327
  · exact valid328
  · exact valid329
  · exact valid330
  · exact valid331
  · exact valid332
  · exact valid333
  · exact valid334
  · exact valid335
  · exact valid336
  · exact valid337
  · exact valid338
  · exact valid339
  · exact valid340
  · exact valid341
  · exact valid342
  · exact valid343
  · exact valid344
  · exact valid345
  · exact valid346
  · exact valid347
  · exact valid348
  · exact valid349
  · exact valid350
  · exact valid351
  · exact valid352
  · exact valid353
  · exact valid354
  · exact valid355
  · exact valid356
  · exact valid357
  · exact valid358
  · exact valid359
  · exact valid360
  · exact valid361
  · exact valid362
  · exact valid363
  · exact valid364
  · exact valid365
  · exact valid366
  · exact valid367
  · exact valid368
  · exact valid369
  · exact valid370
  · exact valid371
  · exact valid372
  · exact valid373
  · exact valid374
  · exact valid375
  · exact valid376
  · exact valid377
  · exact valid378
  · exact valid379
  · exact valid380
  · exact valid381
  · exact valid382
  · exact valid383
  · exact valid384
  · exact valid385
  · exact valid386
  · exact valid387
  · exact valid388
  · exact valid389
  · exact valid390
  · exact valid391
  · exact valid392
  · exact valid393
  · exact valid394
  · exact valid395
  · exact valid396
  · exact valid397
  · exact valid398
  · exact valid399
  · exact valid400
  · exact valid401
  · exact valid402
  · exact valid403
  · exact valid404
  · exact valid405
  · exact valid406
  · exact valid407
  · exact valid408
  · exact valid409
  · exact valid410
  · exact valid411
  · exact valid412
  · exact valid413
  · exact valid414
  · exact valid415
  · exact valid416
  · exact valid417
  · exact valid418
  · exact valid419
  · exact valid420
  · exact valid421
  · exact valid422
  · exact valid423
  · exact valid424
  · exact valid425
  · exact valid426
  · exact valid427
  · exact valid428
  · exact valid429
  · exact valid430
  · exact valid431
  · exact valid432
  · exact valid433
  · exact valid434
  · exact valid435
  · exact valid436
  · exact valid437
  · exact valid438
  · exact valid439
  · exact valid440
  · exact valid441
  · exact valid442
  · exact valid443
  · exact valid444
  · exact valid445
  · exact valid446
  · exact valid447
  · exact valid448
  · exact valid449
  · exact valid450
  · exact valid451
  · exact valid452
  · exact valid453
  · exact valid454
  · exact valid455
  · exact valid456
  · exact valid457
  · exact valid458
  · exact valid459
  · exact valid460
  · exact valid461
  · exact valid462
  · exact valid463
  · exact valid464
  · exact valid465
  · exact valid466
  · exact valid467
  · exact valid468
  · exact valid469
  · exact valid470
  · exact valid471
  · exact valid472
  · exact valid473
  · exact valid474
  · exact valid475
  · exact valid476
  · exact valid477
  · exact valid478
  · exact valid479
  · exact valid480
  · exact valid481
  · exact valid482
  · exact valid483
  · exact valid484
  · exact valid485
  · exact valid486
  · exact valid487
  · exact valid488
  · exact valid489
  · exact valid490
  · exact valid491
  · exact valid492
  · exact valid493
  · exact valid494
  · exact valid495
  · exact valid496
  · exact valid497
  · exact valid498
  · exact valid499
  · exact valid500
  · exact valid501
  · exact valid502
  · exact valid503
  · exact valid504
  · exact valid505
  · exact valid506
  · exact valid507
  · exact valid508
  · exact valid509
  · exact valid510
  · exact valid511

end EHP.TrigTable
