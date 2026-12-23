module

public import ConnectedSquares.Reduction
public import ConnectedSquares.Data.Part000
public import ConnectedSquares.Data.Part001
public import ConnectedSquares.Data.Part002
public import ConnectedSquares.Data.Part003
public import ConnectedSquares.Data.Part004
public import ConnectedSquares.Data.Part005
public import ConnectedSquares.Data.Part006
public import ConnectedSquares.Data.Part007
public import ConnectedSquares.Data.Part008
public import ConnectedSquares.Data.Part009
public import ConnectedSquares.Data.Part010
public import ConnectedSquares.Data.Part011
public import ConnectedSquares.Data.Part012
public import ConnectedSquares.Data.Part013
public import ConnectedSquares.Data.Part014
public import ConnectedSquares.Data.Part015
public import ConnectedSquares.Data.Part016
public import ConnectedSquares.Data.Part017
public import ConnectedSquares.Data.Part018
public import ConnectedSquares.Data.Part019
public import ConnectedSquares.Data.Part020
public import ConnectedSquares.Data.Part021
public import ConnectedSquares.Data.Part022
public import ConnectedSquares.Data.Part023
public import ConnectedSquares.Data.Part024
public import ConnectedSquares.Data.Part025
public import ConnectedSquares.Data.Part026
public import ConnectedSquares.Data.Part027
public import ConnectedSquares.Data.Part028
public import ConnectedSquares.Data.Part029
public import ConnectedSquares.Data.Part030
public import ConnectedSquares.Data.Part031
public import ConnectedSquares.Data.Part032
public import ConnectedSquares.Data.Part033
public import ConnectedSquares.Data.Part034
public import ConnectedSquares.Data.Part035
public import ConnectedSquares.Data.Part036
public import ConnectedSquares.Data.Part037
public import ConnectedSquares.Data.Part038
public import ConnectedSquares.Data.Part039
public import ConnectedSquares.Data.Part040
public import ConnectedSquares.Data.Part041
public import ConnectedSquares.Data.Part042
public import ConnectedSquares.Data.Part043
public import ConnectedSquares.Data.Part044
public import ConnectedSquares.Data.Part045
public import ConnectedSquares.Data.Part046
public import ConnectedSquares.Data.Part047
public import ConnectedSquares.Data.Part048
public import ConnectedSquares.Data.Part049
public import ConnectedSquares.Data.Part050
public import ConnectedSquares.Data.Part051
public import ConnectedSquares.Data.Part052
public import ConnectedSquares.Data.Part053
public import ConnectedSquares.Data.Part054
public import ConnectedSquares.Data.Part055
public import ConnectedSquares.Data.Part056
public import ConnectedSquares.Data.Part057
public import ConnectedSquares.Data.Part058
public import ConnectedSquares.Data.Part059
public import ConnectedSquares.Data.Part060
public import ConnectedSquares.Data.Part061
public import ConnectedSquares.Data.Part062
public import ConnectedSquares.Data.Part063
public import ConnectedSquares.Data.Part064
public import ConnectedSquares.Data.Part065
public import ConnectedSquares.Data.Part066
public import ConnectedSquares.Data.Part067
public import ConnectedSquares.Data.Part068
public import ConnectedSquares.Data.Part069
public import ConnectedSquares.Data.Part070
public import ConnectedSquares.Data.Part071
public import ConnectedSquares.Data.Part072
public import ConnectedSquares.Data.Part073
public import ConnectedSquares.Data.Part074
public import ConnectedSquares.Data.Part075
public import ConnectedSquares.Data.Part076
public import ConnectedSquares.Data.Part077
public import ConnectedSquares.Data.Part078
public import ConnectedSquares.Data.Part079
public import ConnectedSquares.Data.Part080
public import ConnectedSquares.Data.Part081
public import ConnectedSquares.Data.Part082
public import ConnectedSquares.Data.Part083
public import ConnectedSquares.Data.Part084
public import ConnectedSquares.Data.Part085
public import ConnectedSquares.Data.Part086
public import ConnectedSquares.Data.Part087
public import ConnectedSquares.Data.Part088
public import ConnectedSquares.Data.Part089
public import ConnectedSquares.Data.Part090
public import ConnectedSquares.Data.Part091
public import ConnectedSquares.Data.Part092
public import ConnectedSquares.Data.Part093
public import ConnectedSquares.Data.Part094
public import ConnectedSquares.Data.Part095
public import ConnectedSquares.Data.Part096
public import ConnectedSquares.Data.Part097
public import ConnectedSquares.Data.Part098
public import ConnectedSquares.Data.Part099
public import ConnectedSquares.Data.Part100
public import ConnectedSquares.Data.Part101
public import ConnectedSquares.Data.Part102
public import ConnectedSquares.Data.Part103
public import ConnectedSquares.Data.Part104
public import ConnectedSquares.Data.Part105
public import ConnectedSquares.Data.Part106
public import ConnectedSquares.Data.Part107
public import ConnectedSquares.Data.Part108
public import ConnectedSquares.Data.Part109
public import ConnectedSquares.Data.Part110
public import ConnectedSquares.Data.Part111
public import ConnectedSquares.Data.Part112
public import ConnectedSquares.Data.Part113
public import ConnectedSquares.Data.Part114
public import ConnectedSquares.Data.Part115
public import ConnectedSquares.Data.Part116
public import ConnectedSquares.Data.Part117
public import ConnectedSquares.Data.Part118
public import ConnectedSquares.Data.Part119
public import ConnectedSquares.Data.Part120
public import ConnectedSquares.Data.Part121
public import ConnectedSquares.Data.Part122
public import ConnectedSquares.Data.Part123
public import ConnectedSquares.Data.Part124
public import ConnectedSquares.Data.Part125
public import ConnectedSquares.Data.Part126
public import ConnectedSquares.Data.Part127

/-!
# The two starting states are refuted

Generated by `scripts/certificates.cc` and `scripts/write_pieces.py`.
-/

@[expose] public section

namespace ConnectedSquares.Data

theorem nil : ∀ s ∈ ([] : List State), Refuted 25 s := by simp

theorem cons {a : State} {l : List State} (h : Refuted 25 a)
    (hl : ∀ s ∈ l, Refuted 25 s) : ∀ s ∈ a :: l, Refuted 25 s :=
  List.forall_mem_cons.2 ⟨h, hl⟩

theorem r0 : Refuted 25 s0 :=
  refuted_of_run p0 nil
theorem r1 : Refuted 25 s1 :=
  refuted_of_run p1 nil
theorem r2 : Refuted 25 s2 :=
  refuted_of_run p2 nil
theorem r3 : Refuted 25 s3 :=
  refuted_of_run p3 nil
theorem r4 : Refuted 25 s4 :=
  refuted_of_run p4 nil
theorem r5 : Refuted 25 s5 :=
  refuted_of_run p5 nil
theorem r6 : Refuted 25 s6 :=
  refuted_of_run p6 nil
theorem r7 : Refuted 25 s7 :=
  refuted_of_run p7 (cons r6 nil)
theorem r8 : Refuted 25 s8 :=
  refuted_of_run p8 (cons r7 nil)
theorem r9 : Refuted 25 s9 :=
  refuted_of_run p9 nil
theorem r10 : Refuted 25 s10 :=
  refuted_of_run p10 nil
theorem r11 : Refuted 25 s11 :=
  refuted_of_run p11 nil
theorem r12 : Refuted 25 s12 :=
  refuted_of_run p12 nil
theorem r13 : Refuted 25 s13 :=
  refuted_of_run p13 nil
theorem r14 : Refuted 25 s14 :=
  refuted_of_run p14 nil
theorem r15 : Refuted 25 s15 :=
  refuted_of_run p15 (cons r1 (cons r2 (cons r3 (cons r4 (cons r5 (cons r8 (cons r9 (cons r10 (cons
  r11 (cons r12 (cons r13 (cons r14 nil))))))))))))
theorem r16 : Refuted 25 s16 :=
  refuted_of_run p16 nil
theorem r17 : Refuted 25 s17 :=
  refuted_of_run p17 nil
theorem r18 : Refuted 25 s18 :=
  refuted_of_run p18 nil
theorem r19 : Refuted 25 s19 :=
  refuted_of_run p19 nil
theorem r20 : Refuted 25 s20 :=
  refuted_of_run p20 nil
theorem r21 : Refuted 25 s21 :=
  refuted_of_run p21 nil
theorem r22 : Refuted 25 s22 :=
  refuted_of_run p22 nil
theorem r23 : Refuted 25 s23 :=
  refuted_of_run p23 nil
theorem r24 : Refuted 25 s24 :=
  refuted_of_run p24 nil
theorem r25 : Refuted 25 s25 :=
  refuted_of_run p25 nil
theorem r26 : Refuted 25 s26 :=
  refuted_of_run p26 nil
theorem r27 : Refuted 25 s27 :=
  refuted_of_run p27 nil
theorem r28 : Refuted 25 s28 :=
  refuted_of_run p28 nil
theorem r29 : Refuted 25 s29 :=
  refuted_of_run p29 nil
theorem r30 : Refuted 25 s30 :=
  refuted_of_run p30 nil
theorem r31 : Refuted 25 s31 :=
  refuted_of_run p31 nil
theorem r32 : Refuted 25 s32 :=
  refuted_of_run p32 nil
theorem r33 : Refuted 25 s33 :=
  refuted_of_run p33 (cons r32 nil)
theorem r34 : Refuted 25 s34 :=
  refuted_of_run p34 (cons r33 nil)
theorem r35 : Refuted 25 s35 :=
  refuted_of_run p35 (cons r34 nil)
theorem r36 : Refuted 25 s36 :=
  refuted_of_run p36 nil
theorem r37 : Refuted 25 s37 :=
  refuted_of_run p37 (cons r36 nil)
theorem r38 : Refuted 25 s38 :=
  refuted_of_run p38 nil
theorem r39 : Refuted 25 s39 :=
  refuted_of_run p39 nil
theorem r40 : Refuted 25 s40 :=
  refuted_of_run p40 nil
theorem r41 : Refuted 25 s41 :=
  refuted_of_run p41 nil
theorem r42 : Refuted 25 s42 :=
  refuted_of_run p42 nil
theorem r43 : Refuted 25 s43 :=
  refuted_of_run p43 nil
theorem r44 : Refuted 25 s44 :=
  refuted_of_run p44 (cons r16 (cons r17 (cons r18 (cons r19 (cons r20 (cons r21 (cons r22 (cons
  r23 (cons r24 (cons r25 (cons r26 (cons r27 (cons r28 (cons r29 (cons r30 (cons r31 (cons r35
  (cons r37 (cons r38 (cons r39 (cons r40 (cons r41 (cons r42 (cons r43 nil))))))))))))))))))))))))
theorem r45 : Refuted 25 s45 :=
  refuted_of_run p45 nil
theorem r46 : Refuted 25 s46 :=
  refuted_of_run p46 nil
theorem r47 : Refuted 25 s47 :=
  refuted_of_run p47 nil
theorem r48 : Refuted 25 s48 :=
  refuted_of_run p48 nil
theorem r49 : Refuted 25 s49 :=
  refuted_of_run p49 nil
theorem r50 : Refuted 25 s50 :=
  refuted_of_run p50 (cons r49 nil)
theorem r51 : Refuted 25 s51 :=
  refuted_of_run p51 nil
theorem r52 : Refuted 25 s52 :=
  refuted_of_run p52 nil
theorem r53 : Refuted 25 s53 :=
  refuted_of_run p53 nil
theorem r54 : Refuted 25 s54 :=
  refuted_of_run p54 nil
theorem r55 : Refuted 25 s55 :=
  refuted_of_run p55 (cons r52 (cons r53 (cons r54 nil)))
theorem r56 : Refuted 25 s56 :=
  refuted_of_run p56 (cons r48 (cons r50 (cons r51 (cons r55 nil))))
theorem r57 : Refuted 25 s57 :=
  refuted_of_run p57 nil
theorem r58 : Refuted 25 s58 :=
  refuted_of_run p58 nil
theorem r59 : Refuted 25 s59 :=
  refuted_of_run p59 (cons r58 nil)
theorem r60 : Refuted 25 s60 :=
  refuted_of_run p60 nil
theorem r61 : Refuted 25 s61 :=
  refuted_of_run p61 nil
theorem r62 : Refuted 25 s62 :=
  refuted_of_run p62 (cons r60 (cons r61 nil))
theorem r63 : Refuted 25 s63 :=
  refuted_of_run p63 (cons r57 (cons r59 (cons r62 nil)))
theorem r64 : Refuted 25 s64 :=
  refuted_of_run p64 nil
theorem r65 : Refuted 25 s65 :=
  refuted_of_run p65 nil
theorem r66 : Refuted 25 s66 :=
  refuted_of_run p66 nil
theorem r67 : Refuted 25 s67 :=
  refuted_of_run p67 nil
theorem r68 : Refuted 25 s68 :=
  refuted_of_run p68 (cons r45 (cons r46 (cons r47 (cons r56 (cons r63 (cons r64 (cons r65 (cons
  r66 (cons r67 nil)))))))))
theorem r69 : Refuted 25 s69 :=
  refuted_of_run p69 nil
theorem r70 : Refuted 25 s70 :=
  refuted_of_run p70 nil
theorem r71 : Refuted 25 s71 :=
  refuted_of_run p71 (cons r69 (cons r70 nil))
theorem r72 : Refuted 25 s72 :=
  refuted_of_run p72 nil
theorem r73 : Refuted 25 s73 :=
  refuted_of_run p73 nil
theorem r74 : Refuted 25 s74 :=
  refuted_of_run p74 nil
theorem r75 : Refuted 25 s75 :=
  refuted_of_run p75 nil
theorem r76 : Refuted 25 s76 :=
  refuted_of_run p76 nil
theorem r77 : Refuted 25 s77 :=
  refuted_of_run p77 nil
theorem r78 : Refuted 25 s78 :=
  refuted_of_run p78 nil
theorem r79 : Refuted 25 s79 :=
  refuted_of_run p79 nil
theorem r80 : Refuted 25 s80 :=
  refuted_of_run p80 (cons r76 (cons r77 (cons r78 (cons r79 nil))))
theorem r81 : Refuted 25 s81 :=
  refuted_of_run p81 (cons r80 nil)
theorem r82 : Refuted 25 s82 :=
  refuted_of_run p82 (cons r68 (cons r71 (cons r72 (cons r73 (cons r74 (cons r75 (cons r81
  nil)))))))
theorem r83 : Refuted 25 s83 :=
  refuted_of_run p83 nil
theorem r84 : Refuted 25 s84 :=
  refuted_of_run p84 nil
theorem r85 : Refuted 25 s85 :=
  refuted_of_run p85 nil
theorem r86 : Refuted 25 s86 :=
  refuted_of_run p86 nil
theorem r87 : Refuted 25 s87 :=
  refuted_of_run p87 nil
theorem r88 : Refuted 25 s88 :=
  refuted_of_run p88 (cons r85 (cons r86 (cons r87 nil)))
theorem r89 : Refuted 25 s89 :=
  refuted_of_run p89 nil
theorem r90 : Refuted 25 s90 :=
  refuted_of_run p90 nil
theorem r91 : Refuted 25 s91 :=
  refuted_of_run p91 nil
theorem r92 : Refuted 25 s92 :=
  refuted_of_run p92 nil
theorem r93 : Refuted 25 s93 :=
  refuted_of_run p93 nil
theorem r94 : Refuted 25 s94 :=
  refuted_of_run p94 (cons r92 (cons r93 nil))
theorem r95 : Refuted 25 s95 :=
  refuted_of_run p95 nil
theorem r96 : Refuted 25 s96 :=
  refuted_of_run p96 nil
theorem r97 : Refuted 25 s97 :=
  refuted_of_run p97 nil
theorem r98 : Refuted 25 s98 :=
  refuted_of_run p98 (cons r97 nil)
theorem r99 : Refuted 25 s99 :=
  refuted_of_run p99 (cons r95 (cons r96 (cons r98 nil)))
theorem r100 : Refuted 25 s100 :=
  refuted_of_run p100 (cons r89 (cons r90 (cons r91 (cons r94 (cons r99 nil)))))
theorem r101 : Refuted 25 s101 :=
  refuted_of_run p101 nil
theorem r102 : Refuted 25 s102 :=
  refuted_of_run p102 nil
theorem r103 : Refuted 25 s103 :=
  refuted_of_run p103 nil
theorem r104 : Refuted 25 s104 :=
  refuted_of_run p104 nil
theorem r105 : Refuted 25 s105 :=
  refuted_of_run p105 nil
theorem r106 : Refuted 25 s106 :=
  refuted_of_run p106 nil
theorem r107 : Refuted 25 s107 :=
  refuted_of_run p107 nil
theorem r108 : Refuted 25 s108 :=
  refuted_of_run p108 (cons r107 nil)
theorem r109 : Refuted 25 s109 :=
  refuted_of_run p109 nil
theorem r110 : Refuted 25 s110 :=
  refuted_of_run p110 nil
theorem r111 : Refuted 25 s111 :=
  refuted_of_run p111 nil
theorem r112 : Refuted 25 s112 :=
  refuted_of_run p112 nil
theorem r113 : Refuted 25 s113 :=
  refuted_of_run p113 nil
theorem r114 : Refuted 25 s114 :=
  refuted_of_run p114 nil
theorem r115 : Refuted 25 s115 :=
  refuted_of_run p115 nil
theorem r116 : Refuted 25 s116 :=
  refuted_of_run p116 nil
theorem r117 : Refuted 25 s117 :=
  refuted_of_run p117 (cons r111 (cons r112 (cons r113 (cons r114 (cons r115 (cons r116 nil))))))
theorem r118 : Refuted 25 s118 :=
  refuted_of_run p118 nil
theorem r119 : Refuted 25 s119 :=
  refuted_of_run p119 (cons r118 nil)
theorem r120 : Refuted 25 s120 :=
  refuted_of_run p120 nil
theorem r121 : Refuted 25 s121 :=
  refuted_of_run p121 nil
theorem r122 : Refuted 25 s122 :=
  refuted_of_run p122 nil
theorem r123 : Refuted 25 s123 :=
  refuted_of_run p123 nil
theorem r124 : Refuted 25 s124 :=
  refuted_of_run p124 nil
theorem r125 : Refuted 25 s125 :=
  refuted_of_run p125 nil
theorem r126 : Refuted 25 s126 :=
  refuted_of_run p126 nil
theorem r127 : Refuted 25 s127 :=
  refuted_of_run p127 nil
theorem r128 : Refuted 25 s128 :=
  refuted_of_run p128 (cons r127 nil)
theorem r129 : Refuted 25 s129 :=
  refuted_of_run p129 nil
theorem r130 : Refuted 25 s130 :=
  refuted_of_run p130 nil
theorem r131 : Refuted 25 s131 :=
  refuted_of_run p131 (cons r130 nil)
theorem r132 : Refuted 25 s132 :=
  refuted_of_run p132 nil
theorem r133 : Refuted 25 s133 :=
  refuted_of_run p133 nil
theorem r134 : Refuted 25 s134 :=
  refuted_of_run p134 (cons r133 nil)
theorem r135 : Refuted 25 s135 :=
  refuted_of_run p135 nil
theorem r136 : Refuted 25 s136 :=
  refuted_of_run p136 nil
theorem r137 : Refuted 25 s137 :=
  refuted_of_run p137 nil
theorem r138 : Refuted 25 s138 :=
  refuted_of_run p138 nil
theorem r139 : Refuted 25 s139 :=
  refuted_of_run p139 nil
theorem r140 : Refuted 25 s140 :=
  refuted_of_run p140 nil
theorem r141 : Refuted 25 s141 :=
  refuted_of_run p141 nil
theorem r142 : Refuted 25 s142 :=
  refuted_of_run p142 nil
theorem r143 : Refuted 25 s143 :=
  refuted_of_run p143 nil
theorem r144 : Refuted 25 s144 :=
  refuted_of_run p144 (cons r129 (cons r131 (cons r132 (cons r134 (cons r135 (cons r136 (cons r137
  (cons r138 (cons r139 (cons r140 (cons r141 (cons r142 (cons r143 nil)))))))))))))
theorem r145 : Refuted 25 s145 :=
  refuted_of_run p145 (cons r121 (cons r122 (cons r123 (cons r124 (cons r125 (cons r126 (cons r128
  (cons r144 nil))))))))
theorem r146 : Refuted 25 s146 :=
  refuted_of_run p146 nil
theorem r147 : Refuted 25 s147 :=
  refuted_of_run p147 nil
theorem r148 : Refuted 25 s148 :=
  refuted_of_run p148 nil
theorem r149 : Refuted 25 s149 :=
  refuted_of_run p149 nil
theorem r150 : Refuted 25 s150 :=
  refuted_of_run p150 nil
theorem r151 : Refuted 25 s151 :=
  refuted_of_run p151 nil
theorem r152 : Refuted 25 s152 :=
  refuted_of_run p152 nil
theorem r153 : Refuted 25 s153 :=
  refuted_of_run p153 nil
theorem r154 : Refuted 25 s154 :=
  refuted_of_run p154 nil
theorem r155 : Refuted 25 s155 :=
  refuted_of_run p155 nil
theorem r156 : Refuted 25 s156 :=
  refuted_of_run p156 nil
theorem r157 : Refuted 25 s157 :=
  refuted_of_run p157 nil
theorem r158 : Refuted 25 s158 :=
  refuted_of_run p158 nil
theorem r159 : Refuted 25 s159 :=
  refuted_of_run p159 nil
theorem r160 : Refuted 25 s160 :=
  refuted_of_run p160 nil
theorem r161 : Refuted 25 s161 :=
  refuted_of_run p161 nil
theorem r162 : Refuted 25 s162 :=
  refuted_of_run p162 (cons r154 (cons r155 (cons r156 (cons r157 (cons r158 (cons r159 (cons r160
  (cons r161 nil))))))))
theorem r163 : Refuted 25 s163 :=
  refuted_of_run p163 nil
theorem r164 : Refuted 25 s164 :=
  refuted_of_run p164 nil
theorem r165 : Refuted 25 s165 :=
  refuted_of_run p165 nil
theorem r166 : Refuted 25 s166 :=
  refuted_of_run p166 nil
theorem r167 : Refuted 25 s167 :=
  refuted_of_run p167 nil
theorem r168 : Refuted 25 s168 :=
  refuted_of_run p168 nil
theorem r169 : Refuted 25 s169 :=
  refuted_of_run p169 nil
theorem r170 : Refuted 25 s170 :=
  refuted_of_run p170 nil
theorem r171 : Refuted 25 s171 :=
  refuted_of_run p171 nil
theorem r172 : Refuted 25 s172 :=
  refuted_of_run p172 nil
theorem r173 : Refuted 25 s173 :=
  refuted_of_run p173 nil
theorem r174 : Refuted 25 s174 :=
  refuted_of_run p174 nil
theorem r175 : Refuted 25 s175 :=
  refuted_of_run p175 nil
theorem r176 : Refuted 25 s176 :=
  refuted_of_run p176 nil
theorem r177 : Refuted 25 s177 :=
  refuted_of_run p177 nil
theorem r178 : Refuted 25 s178 :=
  refuted_of_run p178 (cons r164 (cons r165 (cons r166 (cons r167 (cons r168 (cons r169 (cons r170
  (cons r171 (cons r172 (cons r173 (cons r174 (cons r175 (cons r176 (cons r177 nil))))))))))))))
theorem r179 : Refuted 25 s179 :=
  refuted_of_run p179 nil
theorem r180 : Refuted 25 s180 :=
  refuted_of_run p180 nil
theorem r181 : Refuted 25 s181 :=
  refuted_of_run p181 nil
theorem r182 : Refuted 25 s182 :=
  refuted_of_run p182 nil
theorem r183 : Refuted 25 s183 :=
  refuted_of_run p183 nil
theorem r184 : Refuted 25 s184 :=
  refuted_of_run p184 nil
theorem r185 : Refuted 25 s185 :=
  refuted_of_run p185 nil
theorem r186 : Refuted 25 s186 :=
  refuted_of_run p186 nil
theorem r187 : Refuted 25 s187 :=
  refuted_of_run p187 nil
theorem r188 : Refuted 25 s188 :=
  refuted_of_run p188 nil
theorem r189 : Refuted 25 s189 :=
  refuted_of_run p189 nil
theorem r190 : Refuted 25 s190 :=
  refuted_of_run p190 nil
theorem r191 : Refuted 25 s191 :=
  refuted_of_run p191 nil
theorem r192 : Refuted 25 s192 :=
  refuted_of_run p192 nil
theorem r193 : Refuted 25 s193 :=
  refuted_of_run p193 nil
theorem r194 : Refuted 25 s194 :=
  refuted_of_run p194 (cons r192 (cons r193 nil))
theorem r195 : Refuted 25 s195 :=
  refuted_of_run p195 nil
theorem r196 : Refuted 25 s196 :=
  refuted_of_run p196 (cons r195 nil)
theorem r197 : Refuted 25 s197 :=
  refuted_of_run p197 (cons r196 nil)
theorem r198 : Refuted 25 s198 :=
  refuted_of_run p198 nil
theorem r199 : Refuted 25 s199 :=
  refuted_of_run p199 (cons r194 (cons r197 (cons r198 nil)))
theorem r200 : Refuted 25 s200 :=
  refuted_of_run p200 nil
theorem r201 : Refuted 25 s201 :=
  refuted_of_run p201 nil
theorem r202 : Refuted 25 s202 :=
  refuted_of_run p202 (cons r201 nil)
theorem r203 : Refuted 25 s203 :=
  refuted_of_run p203 nil
theorem r204 : Refuted 25 s204 :=
  refuted_of_run p204 nil
theorem r205 : Refuted 25 s205 :=
  refuted_of_run p205 (cons r200 (cons r202 (cons r203 (cons r204 nil))))
theorem r206 : Refuted 25 s206 :=
  refuted_of_run p206 nil
theorem r207 : Refuted 25 s207 :=
  refuted_of_run p207 nil
theorem r208 : Refuted 25 s208 :=
  refuted_of_run p208 nil
theorem r209 : Refuted 25 s209 :=
  refuted_of_run p209 nil
theorem r210 : Refuted 25 s210 :=
  refuted_of_run p210 nil
theorem r211 : Refuted 25 s211 :=
  refuted_of_run p211 nil
theorem r212 : Refuted 25 s212 :=
  refuted_of_run p212 nil
theorem r213 : Refuted 25 s213 :=
  refuted_of_run p213 nil
theorem r214 : Refuted 25 s214 :=
  refuted_of_run p214 nil
theorem r215 : Refuted 25 s215 :=
  refuted_of_run p215 nil
theorem r216 : Refuted 25 s216 :=
  refuted_of_run p216 (cons r162 (cons r163 (cons r178 (cons r179 (cons r180 (cons r181 (cons r182
  (cons r183 (cons r184 (cons r185 (cons r186 (cons r187 (cons r188 (cons r189 (cons r190 (cons
  r191 (cons r199 (cons r205 (cons r206 (cons r207 (cons r208 (cons r209 (cons r210 (cons r211
  (cons r212 (cons r213 (cons r214 (cons r215 nil))))))))))))))))))))))))))))
theorem r217 : Refuted 25 s217 :=
  refuted_of_run p217 nil
theorem r218 : Refuted 25 s218 :=
  refuted_of_run p218 nil
theorem r219 : Refuted 25 s219 :=
  refuted_of_run p219 nil
theorem r220 : Refuted 25 s220 :=
  refuted_of_run p220 (cons r216 (cons r217 (cons r218 (cons r219 nil))))
theorem r221 : Refuted 25 s221 :=
  refuted_of_run p221 nil
theorem r222 : Refuted 25 s222 :=
  refuted_of_run p222 (cons r221 nil)
theorem r223 : Refuted 25 s223 :=
  refuted_of_run p223 nil
theorem r224 : Refuted 25 s224 :=
  refuted_of_run p224 (cons r223 nil)
theorem r225 : Refuted 25 s225 :=
  refuted_of_run p225 (cons r222 (cons r224 nil))
theorem r226 : Refuted 25 s226 :=
  refuted_of_run p226 nil
theorem r227 : Refuted 25 s227 :=
  refuted_of_run p227 nil
theorem r228 : Refuted 25 s228 :=
  refuted_of_run p228 nil
theorem r229 : Refuted 25 s229 :=
  refuted_of_run p229 nil
theorem r230 : Refuted 25 s230 :=
  refuted_of_run p230 nil
theorem r231 : Refuted 25 s231 :=
  refuted_of_run p231 nil
theorem r232 : Refuted 25 s232 :=
  refuted_of_run p232 (cons r117 (cons r119 (cons r120 (cons r145 (cons r146 (cons r147 (cons r148
  (cons r149 (cons r150 (cons r151 (cons r152 (cons r153 (cons r220 (cons r225 (cons r226 (cons
  r227 (cons r228 (cons r229 (cons r230 (cons r231 nil))))))))))))))))))))
theorem r233 : Refuted 25 s233 :=
  refuted_of_run p233 nil
theorem r234 : Refuted 25 s234 :=
  refuted_of_run p234 (cons r233 nil)
theorem r235 : Refuted 25 s235 :=
  refuted_of_run p235 (cons r232 (cons r234 nil))
theorem r236 : Refuted 25 s236 :=
  refuted_of_run p236 nil
theorem r237 : Refuted 25 s237 :=
  refuted_of_run p237 nil
theorem r238 : Refuted 25 s238 :=
  refuted_of_run p238 nil
theorem r239 : Refuted 25 s239 :=
  refuted_of_run p239 nil
theorem r240 : Refuted 25 s240 :=
  refuted_of_run p240 (cons r239 nil)
theorem r241 : Refuted 25 s241 :=
  refuted_of_run p241 nil
theorem r242 : Refuted 25 s242 :=
  refuted_of_run p242 (cons r241 nil)
theorem r243 : Refuted 25 s243 :=
  refuted_of_run p243 (cons r242 nil)
theorem r244 : Refuted 25 s244 :=
  refuted_of_run p244 nil
theorem r245 : Refuted 25 s245 :=
  refuted_of_run p245 nil
theorem r246 : Refuted 25 s246 :=
  refuted_of_run p246 nil
theorem r247 : Refuted 25 s247 :=
  refuted_of_run p247 (cons r244 (cons r245 (cons r246 nil)))
theorem r248 : Refuted 25 s248 :=
  refuted_of_run p248 nil
theorem r249 : Refuted 25 s249 :=
  refuted_of_run p249 (cons r248 nil)
theorem r250 : Refuted 25 s250 :=
  refuted_of_run p250 nil
theorem r251 : Refuted 25 s251 :=
  refuted_of_run p251 (cons r250 nil)
theorem r252 : Refuted 25 s252 :=
  refuted_of_run p252 nil
theorem r253 : Refuted 25 s253 :=
  refuted_of_run p253 nil
theorem r254 : Refuted 25 s254 :=
  refuted_of_run p254 (cons r253 nil)
theorem r255 : Refuted 25 s255 :=
  refuted_of_run p255 nil
theorem r256 : Refuted 25 s256 :=
  refuted_of_run p256 (cons r254 (cons r255 nil))
theorem r257 : Refuted 25 s257 :=
  refuted_of_run p257 nil
theorem r258 : Refuted 25 s258 :=
  refuted_of_run p258 nil
theorem r259 : Refuted 25 s259 :=
  refuted_of_run p259 nil
theorem r260 : Refuted 25 s260 :=
  refuted_of_run p260 nil
theorem r261 : Refuted 25 s261 :=
  refuted_of_run p261 nil
theorem r262 : Refuted 25 s262 :=
  refuted_of_run p262 nil
theorem r263 : Refuted 25 s263 :=
  refuted_of_run p263 nil
theorem r264 : Refuted 25 s264 :=
  refuted_of_run p264 nil
theorem r265 : Refuted 25 s265 :=
  refuted_of_run p265 nil
theorem r266 : Refuted 25 s266 :=
  refuted_of_run p266 nil
theorem r267 : Refuted 25 s267 :=
  refuted_of_run p267 nil
theorem r268 : Refuted 25 s268 :=
  refuted_of_run p268 (cons r267 nil)
theorem r269 : Refuted 25 s269 :=
  refuted_of_run p269 (cons r268 nil)
theorem r270 : Refuted 25 s270 :=
  refuted_of_run p270 nil
theorem r271 : Refuted 25 s271 :=
  refuted_of_run p271 (cons r270 nil)
theorem r272 : Refuted 25 s272 :=
  refuted_of_run p272 (cons r257 (cons r258 (cons r259 (cons r260 (cons r261 (cons r262 (cons r263
  (cons r264 (cons r265 (cons r266 (cons r269 (cons r271 nil))))))))))))
theorem r273 : Refuted 25 s273 :=
  refuted_of_run p273 (cons r272 nil)
theorem r274 : Refuted 25 s274 :=
  refuted_of_run p274 nil
theorem r275 : Refuted 25 s275 :=
  refuted_of_run p275 (cons r274 nil)
theorem r276 : Refuted 25 s276 :=
  refuted_of_run p276 nil
theorem r277 : Refuted 25 s277 :=
  refuted_of_run p277 nil
theorem r278 : Refuted 25 s278 :=
  refuted_of_run p278 (cons r275 (cons r276 (cons r277 nil)))
theorem r279 : Refuted 25 s279 :=
  refuted_of_run p279 nil
theorem r280 : Refuted 25 s280 :=
  refuted_of_run p280 nil
theorem r281 : Refuted 25 s281 :=
  refuted_of_run p281 (cons r280 nil)
theorem r282 : Refuted 25 s282 :=
  refuted_of_run p282 nil
theorem r283 : Refuted 25 s283 :=
  refuted_of_run p283 nil
theorem r284 : Refuted 25 s284 :=
  refuted_of_run p284 (cons r283 nil)
theorem r285 : Refuted 25 s285 :=
  refuted_of_run p285 (cons r281 (cons r282 (cons r284 nil)))
theorem r286 : Refuted 25 s286 :=
  refuted_of_run p286 (cons r273 (cons r278 (cons r279 (cons r285 nil))))
theorem r287 : Refuted 25 s287 :=
  refuted_of_run p287 (cons r251 (cons r252 (cons r256 (cons r286 nil))))
theorem r288 : Refuted 25 s288 :=
  refuted_of_run p288 nil
theorem r289 : Refuted 25 s289 :=
  refuted_of_run p289 nil
theorem r290 : Refuted 25 s290 :=
  refuted_of_run p290 (cons r289 nil)
theorem r291 : Refuted 25 s291 :=
  refuted_of_run p291 nil
theorem r292 : Refuted 25 s292 :=
  refuted_of_run p292 nil
theorem r293 : Refuted 25 s293 :=
  refuted_of_run p293 nil
theorem r294 : Refuted 25 s294 :=
  refuted_of_run p294 nil
theorem r295 : Refuted 25 s295 :=
  refuted_of_run p295 nil
theorem r296 : Refuted 25 s296 :=
  refuted_of_run p296 (cons r290 (cons r291 (cons r292 (cons r293 (cons r294 (cons r295 nil))))))
theorem r297 : Refuted 25 s297 :=
  refuted_of_run p297 nil
theorem r298 : Refuted 25 s298 :=
  refuted_of_run p298 nil
theorem r299 : Refuted 25 s299 :=
  refuted_of_run p299 nil
theorem r300 : Refuted 25 s300 :=
  refuted_of_run p300 (cons r297 (cons r298 (cons r299 nil)))
theorem r301 : Refuted 25 s301 :=
  refuted_of_run p301 (cons r243 (cons r247 (cons r249 (cons r287 (cons r288 (cons r296 (cons r300
  nil)))))))
theorem r302 : Refuted 25 s302 :=
  refuted_of_run p302 nil
theorem r303 : Refuted 25 s303 :=
  refuted_of_run p303 nil
theorem r304 : Refuted 25 s304 :=
  refuted_of_run p304 nil
theorem r305 : Refuted 25 s305 :=
  refuted_of_run p305 nil
theorem r306 : Refuted 25 s306 :=
  refuted_of_run p306 (cons r305 nil)
theorem r307 : Refuted 25 s307 :=
  refuted_of_run p307 nil
theorem r308 : Refuted 25 s308 :=
  refuted_of_run p308 (cons r303 (cons r304 (cons r306 (cons r307 nil))))
theorem r309 : Refuted 25 s309 :=
  refuted_of_run p309 nil
theorem r310 : Refuted 25 s310 :=
  refuted_of_run p310 nil
theorem r311 : Refuted 25 s311 :=
  refuted_of_run p311 nil
theorem r312 : Refuted 25 s312 :=
  refuted_of_run p312 nil
theorem r313 : Refuted 25 s313 :=
  refuted_of_run p313 nil
theorem r314 : Refuted 25 s314 :=
  refuted_of_run p314 nil
theorem r315 : Refuted 25 s315 :=
  refuted_of_run p315 nil
theorem r316 : Refuted 25 s316 :=
  refuted_of_run p316 nil
theorem r317 : Refuted 25 s317 :=
  refuted_of_run p317 nil
theorem r318 : Refuted 25 s318 :=
  refuted_of_run p318 nil
theorem r319 : Refuted 25 s319 :=
  refuted_of_run p319 nil
theorem r320 : Refuted 25 s320 :=
  refuted_of_run p320 nil
theorem r321 : Refuted 25 s321 :=
  refuted_of_run p321 nil
theorem r322 : Refuted 25 s322 :=
  refuted_of_run p322 nil
theorem r323 : Refuted 25 s323 :=
  refuted_of_run p323 nil
theorem r324 : Refuted 25 s324 :=
  refuted_of_run p324 nil
theorem r325 : Refuted 25 s325 :=
  refuted_of_run p325 nil
theorem r326 : Refuted 25 s326 :=
  refuted_of_run p326 nil
theorem r327 : Refuted 25 s327 :=
  refuted_of_run p327 nil
theorem r328 : Refuted 25 s328 :=
  refuted_of_run p328 (cons r308 (cons r309 (cons r310 (cons r311 (cons r312 (cons r313 (cons r314
  (cons r315 (cons r316 (cons r317 (cons r318 (cons r319 (cons r320 (cons r321 (cons r322 (cons
  r323 (cons r324 (cons r325 (cons r326 (cons r327 nil))))))))))))))))))))
theorem r329 : Refuted 25 s329 :=
  refuted_of_run p329 nil
theorem r330 : Refuted 25 s330 :=
  refuted_of_run p330 nil
theorem r331 : Refuted 25 s331 :=
  refuted_of_run p331 nil
theorem r332 : Refuted 25 s332 :=
  refuted_of_run p332 nil
theorem r333 : Refuted 25 s333 :=
  refuted_of_run p333 nil
theorem r334 : Refuted 25 s334 :=
  refuted_of_run p334 nil
theorem r335 : Refuted 25 s335 :=
  refuted_of_run p335 nil
theorem r336 : Refuted 25 s336 :=
  refuted_of_run p336 nil
theorem r337 : Refuted 25 s337 :=
  refuted_of_run p337 nil
theorem r338 : Refuted 25 s338 :=
  refuted_of_run p338 nil
theorem r339 : Refuted 25 s339 :=
  refuted_of_run p339 nil
theorem r340 : Refuted 25 s340 :=
  refuted_of_run p340 nil
theorem r341 : Refuted 25 s341 :=
  refuted_of_run p341 nil
theorem r342 : Refuted 25 s342 :=
  refuted_of_run p342 nil
theorem r343 : Refuted 25 s343 :=
  refuted_of_run p343 nil
theorem r344 : Refuted 25 s344 :=
  refuted_of_run p344 nil
theorem r345 : Refuted 25 s345 :=
  refuted_of_run p345 nil
theorem r346 : Refuted 25 s346 :=
  refuted_of_run p346 nil
theorem r347 : Refuted 25 s347 :=
  refuted_of_run p347 nil
theorem r348 : Refuted 25 s348 :=
  refuted_of_run p348 nil
theorem r349 : Refuted 25 s349 :=
  refuted_of_run p349 nil
theorem r350 : Refuted 25 s350 :=
  refuted_of_run p350 nil
theorem r351 : Refuted 25 s351 :=
  refuted_of_run p351 nil
theorem r352 : Refuted 25 s352 :=
  refuted_of_run p352 nil
theorem r353 : Refuted 25 s353 :=
  refuted_of_run p353 nil
theorem r354 : Refuted 25 s354 :=
  refuted_of_run p354 (cons r352 (cons r353 nil))
theorem r355 : Refuted 25 s355 :=
  refuted_of_run p355 nil
theorem r356 : Refuted 25 s356 :=
  refuted_of_run p356 nil
theorem r357 : Refuted 25 s357 :=
  refuted_of_run p357 nil
theorem r358 : Refuted 25 s358 :=
  refuted_of_run p358 (cons r356 (cons r357 nil))
theorem r359 : Refuted 25 s359 :=
  refuted_of_run p359 nil
theorem r360 : Refuted 25 s360 :=
  refuted_of_run p360 nil
theorem r361 : Refuted 25 s361 :=
  refuted_of_run p361 nil
theorem r362 : Refuted 25 s362 :=
  refuted_of_run p362 (cons r360 (cons r361 nil))
theorem r363 : Refuted 25 s363 :=
  refuted_of_run p363 (cons r355 (cons r358 (cons r359 (cons r362 nil))))
theorem r364 : Refuted 25 s364 :=
  refuted_of_run p364 nil
theorem r365 : Refuted 25 s365 :=
  refuted_of_run p365 nil
theorem r366 : Refuted 25 s366 :=
  refuted_of_run p366 nil
theorem r367 : Refuted 25 s367 :=
  refuted_of_run p367 nil
theorem r368 : Refuted 25 s368 :=
  refuted_of_run p368 nil
theorem r369 : Refuted 25 s369 :=
  refuted_of_run p369 nil
theorem r370 : Refuted 25 s370 :=
  refuted_of_run p370 (cons r301 (cons r302 (cons r328 (cons r329 (cons r330 (cons r331 (cons r332
  (cons r333 (cons r334 (cons r335 (cons r336 (cons r337 (cons r338 (cons r339 (cons r340 (cons
  r341 (cons r342 (cons r343 (cons r344 (cons r345 (cons r346 (cons r347 (cons r348 (cons r349
  (cons r350 (cons r351 (cons r354 (cons r363 (cons r364 (cons r365 (cons r366 (cons r367 (cons
  r368 (cons r369 nil))))))))))))))))))))))))))))))))))
theorem r371 : Refuted 25 s371 :=
  refuted_of_run p371 nil
theorem r372 : Refuted 25 s372 :=
  refuted_of_run p372 (cons r371 nil)
theorem r373 : Refuted 25 s373 :=
  refuted_of_run p373 nil
theorem r374 : Refuted 25 s374 :=
  refuted_of_run p374 (cons r372 (cons r373 nil))
theorem r375 : Refuted 25 s375 :=
  refuted_of_run p375 nil
theorem r376 : Refuted 25 s376 :=
  refuted_of_run p376 nil
theorem r377 : Refuted 25 s377 :=
  refuted_of_run p377 nil
theorem r378 : Refuted 25 s378 :=
  refuted_of_run p378 nil
theorem r379 : Refuted 25 s379 :=
  refuted_of_run p379 nil
theorem r380 : Refuted 25 s380 :=
  refuted_of_run p380 nil
theorem r381 : Refuted 25 s381 :=
  refuted_of_run p381 (cons r380 nil)
theorem r382 : Refuted 25 s382 :=
  refuted_of_run p382 nil
theorem r383 : Refuted 25 s383 :=
  refuted_of_run p383 (cons r377 (cons r378 (cons r379 (cons r381 (cons r382 nil)))))
theorem r384 : Refuted 25 s384 :=
  refuted_of_run p384 nil
theorem r385 : Refuted 25 s385 :=
  refuted_of_run p385 (cons r384 nil)
theorem r386 : Refuted 25 s386 :=
  refuted_of_run p386 nil
theorem r387 : Refuted 25 s387 :=
  refuted_of_run p387 (cons r383 (cons r385 (cons r386 nil)))
theorem r388 : Refuted 25 s388 :=
  refuted_of_run p388 (cons r240 (cons r370 (cons r374 (cons r375 (cons r376 (cons r387 nil))))))
theorem r389 : Refuted 25 s389 :=
  refuted_of_run p389 nil
theorem r390 : Refuted 25 s390 :=
  refuted_of_run p390 nil
theorem r391 : Refuted 25 s391 :=
  refuted_of_run p391 nil
theorem r392 : Refuted 25 s392 :=
  refuted_of_run p392 nil
theorem r393 : Refuted 25 s393 :=
  refuted_of_run p393 nil
theorem r394 : Refuted 25 s394 :=
  refuted_of_run p394 nil
theorem r395 : Refuted 25 s395 :=
  refuted_of_run p395 nil
theorem r396 : Refuted 25 s396 :=
  refuted_of_run p396 nil
theorem r397 : Refuted 25 s397 :=
  refuted_of_run p397 (cons r391 (cons r392 (cons r393 (cons r394 (cons r395 (cons r396 nil))))))
theorem r398 : Refuted 25 s398 :=
  refuted_of_run p398 nil
theorem r399 : Refuted 25 s399 :=
  refuted_of_run p399 (cons r398 nil)
theorem r400 : Refuted 25 s400 :=
  refuted_of_run p400 nil
theorem r401 : Refuted 25 s401 :=
  refuted_of_run p401 nil
theorem r402 : Refuted 25 s402 :=
  refuted_of_run p402 nil
theorem r403 : Refuted 25 s403 :=
  refuted_of_run p403 nil
theorem r404 : Refuted 25 s404 :=
  refuted_of_run p404 nil
theorem r405 : Refuted 25 s405 :=
  refuted_of_run p405 nil
theorem r406 : Refuted 25 s406 :=
  refuted_of_run p406 nil
theorem r407 : Refuted 25 s407 :=
  refuted_of_run p407 nil
theorem r408 : Refuted 25 s408 :=
  refuted_of_run p408 nil
theorem r409 : Refuted 25 s409 :=
  refuted_of_run p409 nil
theorem r410 : Refuted 25 s410 :=
  refuted_of_run p410 (cons r403 (cons r404 (cons r405 (cons r406 (cons r407 (cons r408 (cons r409
  nil)))))))
theorem r411 : Refuted 25 s411 :=
  refuted_of_run p411 (cons r410 nil)
theorem r412 : Refuted 25 s412 :=
  refuted_of_run p412 nil
theorem r413 : Refuted 25 s413 :=
  refuted_of_run p413 (cons r412 nil)
theorem r414 : Refuted 25 s414 :=
  refuted_of_run p414 (cons r413 nil)
theorem r415 : Refuted 25 s415 :=
  refuted_of_run p415 nil
theorem r416 : Refuted 25 s416 :=
  refuted_of_run p416 (cons r415 nil)
theorem r417 : Refuted 25 s417 :=
  refuted_of_run p417 nil
theorem r418 : Refuted 25 s418 :=
  refuted_of_run p418 (cons r416 (cons r417 nil))
theorem r419 : Refuted 25 s419 :=
  refuted_of_run p419 (cons r411 (cons r414 (cons r418 nil)))
theorem r420 : Refuted 25 s420 :=
  refuted_of_run p420 nil
theorem r421 : Refuted 25 s421 :=
  refuted_of_run p421 nil
theorem r422 : Refuted 25 s422 :=
  refuted_of_run p422 nil
theorem r423 : Refuted 25 s423 :=
  refuted_of_run p423 (cons r402 (cons r419 (cons r420 (cons r421 (cons r422 nil)))))
theorem r424 : Refuted 25 s424 :=
  refuted_of_run p424 nil
theorem r425 : Refuted 25 s425 :=
  refuted_of_run p425 nil
theorem r426 : Refuted 25 s426 :=
  refuted_of_run p426 nil
theorem r427 : Refuted 25 s427 :=
  refuted_of_run p427 nil
theorem r428 : Refuted 25 s428 :=
  refuted_of_run p428 (cons r425 (cons r426 (cons r427 nil)))
theorem r429 : Refuted 25 s429 :=
  refuted_of_run p429 nil
theorem r430 : Refuted 25 s430 :=
  refuted_of_run p430 nil
theorem r431 : Refuted 25 s431 :=
  refuted_of_run p431 nil
theorem r432 : Refuted 25 s432 :=
  refuted_of_run p432 nil
theorem r433 : Refuted 25 s433 :=
  refuted_of_run p433 (cons r400 (cons r401 (cons r423 (cons r424 (cons r428 (cons r429 (cons r430
  (cons r431 (cons r432 nil)))))))))
theorem r434 : Refuted 25 s434 :=
  refuted_of_run p434 nil
theorem r435 : Refuted 25 s435 :=
  refuted_of_run p435 nil
theorem r436 : Refuted 25 s436 :=
  refuted_of_run p436 nil
theorem r437 : Refuted 25 s437 :=
  refuted_of_run p437 nil
theorem r438 : Refuted 25 s438 :=
  refuted_of_run p438 nil
theorem r439 : Refuted 25 s439 :=
  refuted_of_run p439 (cons r438 nil)
theorem r440 : Refuted 25 s440 :=
  refuted_of_run p440 (cons r437 (cons r439 nil))
theorem r441 : Refuted 25 s441 :=
  refuted_of_run p441 nil
theorem r442 : Refuted 25 s442 :=
  refuted_of_run p442 nil
theorem r443 : Refuted 25 s443 :=
  refuted_of_run p443 nil
theorem r444 : Refuted 25 s444 :=
  refuted_of_run p444 nil
theorem r445 : Refuted 25 s445 :=
  refuted_of_run p445 nil
theorem r446 : Refuted 25 s446 :=
  refuted_of_run p446 nil
theorem r447 : Refuted 25 s447 :=
  refuted_of_run p447 nil
theorem r448 : Refuted 25 s448 :=
  refuted_of_run p448 nil
theorem r449 : Refuted 25 s449 :=
  refuted_of_run p449 nil
theorem r450 : Refuted 25 s450 :=
  refuted_of_run p450 nil
theorem r451 : Refuted 25 s451 :=
  refuted_of_run p451 nil
theorem r452 : Refuted 25 s452 :=
  refuted_of_run p452 (cons r448 (cons r449 (cons r450 (cons r451 nil))))
theorem r453 : Refuted 25 s453 :=
  refuted_of_run p453 (cons r452 nil)
theorem r454 : Refuted 25 s454 :=
  refuted_of_run p454 nil
theorem r455 : Refuted 25 s455 :=
  refuted_of_run p455 nil
theorem r456 : Refuted 25 s456 :=
  refuted_of_run p456 (cons r455 nil)
theorem r457 : Refuted 25 s457 :=
  refuted_of_run p457 nil
theorem r458 : Refuted 25 s458 :=
  refuted_of_run p458 nil
theorem r459 : Refuted 25 s459 :=
  refuted_of_run p459 (cons r454 (cons r456 (cons r457 (cons r458 nil))))
theorem r460 : Refuted 25 s460 :=
  refuted_of_run p460 (cons r459 nil)
theorem r461 : Refuted 25 s461 :=
  refuted_of_run p461 (cons r445 (cons r446 (cons r447 (cons r453 (cons r460 nil)))))
theorem r462 : Refuted 25 s462 :=
  refuted_of_run p462 (cons r461 nil)
theorem r463 : Refuted 25 s463 :=
  refuted_of_run p463 nil
theorem r464 : Refuted 25 s464 :=
  refuted_of_run p464 nil
theorem r465 : Refuted 25 s465 :=
  refuted_of_run p465 nil
theorem r466 : Refuted 25 s466 :=
  refuted_of_run p466 nil
theorem r467 : Refuted 25 s467 :=
  refuted_of_run p467 nil
theorem r468 : Refuted 25 s468 :=
  refuted_of_run p468 nil
theorem r469 : Refuted 25 s469 :=
  refuted_of_run p469 nil
theorem r470 : Refuted 25 s470 :=
  refuted_of_run p470 nil
theorem r471 : Refuted 25 s471 :=
  refuted_of_run p471 nil
theorem r472 : Refuted 25 s472 :=
  refuted_of_run p472 nil
theorem r473 : Refuted 25 s473 :=
  refuted_of_run p473 nil
theorem r474 : Refuted 25 s474 :=
  refuted_of_run p474 nil
theorem r475 : Refuted 25 s475 :=
  refuted_of_run p475 nil
theorem r476 : Refuted 25 s476 :=
  refuted_of_run p476 nil
theorem r477 : Refuted 25 s477 :=
  refuted_of_run p477 nil
theorem r478 : Refuted 25 s478 :=
  refuted_of_run p478 nil
theorem r479 : Refuted 25 s479 :=
  refuted_of_run p479 (cons r477 (cons r478 nil))
theorem r480 : Refuted 25 s480 :=
  refuted_of_run p480 (cons r435 (cons r436 (cons r440 (cons r441 (cons r442 (cons r443 (cons r444
  (cons r462 (cons r463 (cons r464 (cons r465 (cons r466 (cons r467 (cons r468 (cons r469 (cons
  r470 (cons r471 (cons r472 (cons r473 (cons r474 (cons r475 (cons r476 (cons r479
  nil)))))))))))))))))))))))
theorem r481 : Refuted 25 s481 :=
  refuted_of_run p481 nil
theorem r482 : Refuted 25 s482 :=
  refuted_of_run p482 nil
theorem r483 : Refuted 25 s483 :=
  refuted_of_run p483 nil
theorem r484 : Refuted 25 s484 :=
  refuted_of_run p484 nil
theorem r485 : Refuted 25 s485 :=
  refuted_of_run p485 nil
theorem r486 : Refuted 25 s486 :=
  refuted_of_run p486 nil
theorem r487 : Refuted 25 s487 :=
  refuted_of_run p487 nil
theorem r488 : Refuted 25 s488 :=
  refuted_of_run p488 (cons r486 (cons r487 nil))
theorem r489 : Refuted 25 s489 :=
  refuted_of_run p489 (cons r484 (cons r485 (cons r488 nil)))
theorem r490 : Refuted 25 s490 :=
  refuted_of_run p490 nil
theorem r491 : Refuted 25 s491 :=
  refuted_of_run p491 nil
theorem r492 : Refuted 25 s492 :=
  refuted_of_run p492 nil
theorem r493 : Refuted 25 s493 :=
  refuted_of_run p493 nil
theorem r494 : Refuted 25 s494 :=
  refuted_of_run p494 (cons r492 (cons r493 nil))
theorem r495 : Refuted 25 s495 :=
  refuted_of_run p495 (cons r490 (cons r491 (cons r494 nil)))
theorem r496 : Refuted 25 s496 :=
  refuted_of_run p496 (cons r480 (cons r481 (cons r482 (cons r483 (cons r489 (cons r495 nil))))))
theorem r497 : Refuted 25 s497 :=
  refuted_of_run p497 nil
theorem r498 : Refuted 25 s498 :=
  refuted_of_run p498 (cons r496 (cons r497 nil))
theorem r499 : Refuted 25 s499 :=
  refuted_of_run p499 nil
theorem r500 : Refuted 25 s500 :=
  refuted_of_run p500 nil
theorem r501 : Refuted 25 s501 :=
  refuted_of_run p501 nil
theorem r502 : Refuted 25 s502 :=
  refuted_of_run p502 nil
theorem r503 : Refuted 25 s503 :=
  refuted_of_run p503 nil
theorem r504 : Refuted 25 s504 :=
  refuted_of_run p504 nil
theorem r505 : Refuted 25 s505 :=
  refuted_of_run p505 nil
theorem r506 : Refuted 25 s506 :=
  refuted_of_run p506 (cons r503 (cons r504 (cons r505 nil)))
theorem r507 : Refuted 25 s507 :=
  refuted_of_run p507 (cons r506 nil)
theorem r508 : Refuted 25 s508 :=
  refuted_of_run p508 nil
theorem r509 : Refuted 25 s509 :=
  refuted_of_run p509 nil
theorem r510 : Refuted 25 s510 :=
  refuted_of_run p510 nil
theorem r511 : Refuted 25 s511 :=
  refuted_of_run p511 nil
theorem r512 : Refuted 25 s512 :=
  refuted_of_run p512 nil
theorem r513 : Refuted 25 s513 :=
  refuted_of_run p513 nil
theorem r514 : Refuted 25 s514 :=
  refuted_of_run p514 (cons r513 nil)
theorem r515 : Refuted 25 s515 :=
  refuted_of_run p515 nil
theorem r516 : Refuted 25 s516 :=
  refuted_of_run p516 nil
theorem r517 : Refuted 25 s517 :=
  refuted_of_run p517 nil
theorem r518 : Refuted 25 s518 :=
  refuted_of_run p518 nil
theorem r519 : Refuted 25 s519 :=
  refuted_of_run p519 (cons r517 (cons r518 nil))
theorem r520 : Refuted 25 s520 :=
  refuted_of_run p520 nil
theorem r521 : Refuted 25 s521 :=
  refuted_of_run p521 nil
theorem r522 : Refuted 25 s522 :=
  refuted_of_run p522 nil
theorem r523 : Refuted 25 s523 :=
  refuted_of_run p523 nil
theorem r524 : Refuted 25 s524 :=
  refuted_of_run p524 nil
theorem r525 : Refuted 25 s525 :=
  refuted_of_run p525 nil
theorem r526 : Refuted 25 s526 :=
  refuted_of_run p526 nil
theorem r527 : Refuted 25 s527 :=
  refuted_of_run p527 nil
theorem r528 : Refuted 25 s528 :=
  refuted_of_run p528 nil
theorem r529 : Refuted 25 s529 :=
  refuted_of_run p529 nil
theorem r530 : Refuted 25 s530 :=
  refuted_of_run p530 nil
theorem r531 : Refuted 25 s531 :=
  refuted_of_run p531 nil
theorem r532 : Refuted 25 s532 :=
  refuted_of_run p532 (cons r531 nil)
theorem r533 : Refuted 25 s533 :=
  refuted_of_run p533 nil
theorem r534 : Refuted 25 s534 :=
  refuted_of_run p534 nil
theorem r535 : Refuted 25 s535 :=
  refuted_of_run p535 nil
theorem r536 : Refuted 25 s536 :=
  refuted_of_run p536 nil
theorem r537 : Refuted 25 s537 :=
  refuted_of_run p537 nil
theorem r538 : Refuted 25 s538 :=
  refuted_of_run p538 (cons r508 (cons r509 (cons r510 (cons r511 (cons r512 (cons r514 (cons r515
  (cons r516 (cons r519 (cons r520 (cons r521 (cons r522 (cons r523 (cons r524 (cons r525 (cons
  r526 (cons r527 (cons r528 (cons r529 (cons r530 (cons r532 (cons r533 (cons r534 (cons r535
  (cons r536 (cons r537 nil))))))))))))))))))))))))))
theorem r539 : Refuted 25 s539 :=
  refuted_of_run p539 nil
theorem r540 : Refuted 25 s540 :=
  refuted_of_run p540 nil
theorem r541 : Refuted 25 s541 :=
  refuted_of_run p541 nil
theorem r542 : Refuted 25 s542 :=
  refuted_of_run p542 nil
theorem r543 : Refuted 25 s543 :=
  refuted_of_run p543 nil
theorem r544 : Refuted 25 s544 :=
  refuted_of_run p544 nil
theorem r545 : Refuted 25 s545 :=
  refuted_of_run p545 nil
theorem r546 : Refuted 25 s546 :=
  refuted_of_run p546 nil
theorem r547 : Refuted 25 s547 :=
  refuted_of_run p547 nil
theorem r548 : Refuted 25 s548 :=
  refuted_of_run p548 (cons r547 nil)
theorem r549 : Refuted 25 s549 :=
  refuted_of_run p549 nil
theorem r550 : Refuted 25 s550 :=
  refuted_of_run p550 nil
theorem r551 : Refuted 25 s551 :=
  refuted_of_run p551 nil
theorem r552 : Refuted 25 s552 :=
  refuted_of_run p552 (cons r551 nil)
theorem r553 : Refuted 25 s553 :=
  refuted_of_run p553 (cons r552 nil)
theorem r554 : Refuted 25 s554 :=
  refuted_of_run p554 nil
theorem r555 : Refuted 25 s555 :=
  refuted_of_run p555 nil
theorem r556 : Refuted 25 s556 :=
  refuted_of_run p556 nil
theorem r557 : Refuted 25 s557 :=
  refuted_of_run p557 nil
theorem r558 : Refuted 25 s558 :=
  refuted_of_run p558 nil
theorem r559 : Refuted 25 s559 :=
  refuted_of_run p559 nil
theorem r560 : Refuted 25 s560 :=
  refuted_of_run p560 nil
theorem r561 : Refuted 25 s561 :=
  refuted_of_run p561 nil
theorem r562 : Refuted 25 s562 :=
  refuted_of_run p562 nil
theorem r563 : Refuted 25 s563 :=
  refuted_of_run p563 nil
theorem r564 : Refuted 25 s564 :=
  refuted_of_run p564 nil
theorem r565 : Refuted 25 s565 :=
  refuted_of_run p565 nil
theorem r566 : Refuted 25 s566 :=
  refuted_of_run p566 nil
theorem r567 : Refuted 25 s567 :=
  refuted_of_run p567 nil
theorem r568 : Refuted 25 s568 :=
  refuted_of_run p568 (cons r554 (cons r555 (cons r556 (cons r557 (cons r558 (cons r559 (cons r560
  (cons r561 (cons r562 (cons r563 (cons r564 (cons r565 (cons r566 (cons r567 nil))))))))))))))
theorem r569 : Refuted 25 s569 :=
  refuted_of_run p569 (cons r568 nil)
theorem r570 : Refuted 25 s570 :=
  refuted_of_run p570 (cons r569 nil)
theorem r571 : Refuted 25 s571 :=
  refuted_of_run p571 (cons r548 (cons r549 (cons r550 (cons r553 (cons r570 nil)))))
theorem r572 : Refuted 25 s572 :=
  refuted_of_run p572 nil
theorem r573 : Refuted 25 s573 :=
  refuted_of_run p573 nil
theorem r574 : Refuted 25 s574 :=
  refuted_of_run p574 nil
theorem r575 : Refuted 25 s575 :=
  refuted_of_run p575 nil
theorem r576 : Refuted 25 s576 :=
  refuted_of_run p576 nil
theorem r577 : Refuted 25 s577 :=
  refuted_of_run p577 nil
theorem r578 : Refuted 25 s578 :=
  refuted_of_run p578 nil
theorem r579 : Refuted 25 s579 :=
  refuted_of_run p579 nil
theorem r580 : Refuted 25 s580 :=
  refuted_of_run p580 nil
theorem r581 : Refuted 25 s581 :=
  refuted_of_run p581 nil
theorem r582 : Refuted 25 s582 :=
  refuted_of_run p582 nil
theorem r583 : Refuted 25 s583 :=
  refuted_of_run p583 nil
theorem r584 : Refuted 25 s584 :=
  refuted_of_run p584 nil
theorem r585 : Refuted 25 s585 :=
  refuted_of_run p585 nil
theorem r586 : Refuted 25 s586 :=
  refuted_of_run p586 nil
theorem r587 : Refuted 25 s587 :=
  refuted_of_run p587 nil
theorem r588 : Refuted 25 s588 :=
  refuted_of_run p588 (cons r573 (cons r574 (cons r575 (cons r576 (cons r577 (cons r578 (cons r579
  (cons r580 (cons r581 (cons r582 (cons r583 (cons r584 (cons r585 (cons r586 (cons r587
  nil)))))))))))))))
theorem r589 : Refuted 25 s589 :=
  refuted_of_run p589 (cons r588 nil)
theorem r590 : Refuted 25 s590 :=
  refuted_of_run p590 nil
theorem r591 : Refuted 25 s591 :=
  refuted_of_run p591 nil
theorem r592 : Refuted 25 s592 :=
  refuted_of_run p592 nil
theorem r593 : Refuted 25 s593 :=
  refuted_of_run p593 nil
theorem r594 : Refuted 25 s594 :=
  refuted_of_run p594 nil
theorem r595 : Refuted 25 s595 :=
  refuted_of_run p595 nil
theorem r596 : Refuted 25 s596 :=
  refuted_of_run p596 nil
theorem r597 : Refuted 25 s597 :=
  refuted_of_run p597 nil
theorem r598 : Refuted 25 s598 :=
  refuted_of_run p598 nil
theorem r599 : Refuted 25 s599 :=
  refuted_of_run p599 nil
theorem r600 : Refuted 25 s600 :=
  refuted_of_run p600 nil
theorem r601 : Refuted 25 s601 :=
  refuted_of_run p601 nil
theorem r602 : Refuted 25 s602 :=
  refuted_of_run p602 nil
theorem r603 : Refuted 25 s603 :=
  refuted_of_run p603 nil
theorem r604 : Refuted 25 s604 :=
  refuted_of_run p604 nil
theorem r605 : Refuted 25 s605 :=
  refuted_of_run p605 nil
theorem r606 : Refuted 25 s606 :=
  refuted_of_run p606 nil
theorem r607 : Refuted 25 s607 :=
  refuted_of_run p607 nil
theorem r608 : Refuted 25 s608 :=
  refuted_of_run p608 (cons r591 (cons r592 (cons r593 (cons r594 (cons r595 (cons r596 (cons r597
  (cons r598 (cons r599 (cons r600 (cons r601 (cons r602 (cons r603 (cons r604 (cons r605 (cons
  r606 (cons r607 nil)))))))))))))))))
theorem r609 : Refuted 25 s609 :=
  refuted_of_run p609 (cons r608 nil)
theorem r610 : Refuted 25 s610 :=
  refuted_of_run p610 (cons r589 (cons r590 (cons r609 nil)))
theorem r611 : Refuted 25 s611 :=
  refuted_of_run p611 nil
theorem r612 : Refuted 25 s612 :=
  refuted_of_run p612 (cons r610 (cons r611 nil))
theorem r613 : Refuted 25 s613 :=
  refuted_of_run p613 nil
theorem r614 : Refuted 25 s614 :=
  refuted_of_run p614 nil
theorem r615 : Refuted 25 s615 :=
  refuted_of_run p615 (cons r614 nil)
theorem r616 : Refuted 25 s616 :=
  refuted_of_run p616 nil
theorem r617 : Refuted 25 s617 :=
  refuted_of_run p617 nil
theorem r618 : Refuted 25 s618 :=
  refuted_of_run p618 nil
theorem r619 : Refuted 25 s619 :=
  refuted_of_run p619 nil
theorem r620 : Refuted 25 s620 :=
  refuted_of_run p620 nil
theorem r621 : Refuted 25 s621 :=
  refuted_of_run p621 nil
theorem r622 : Refuted 25 s622 :=
  refuted_of_run p622 nil
theorem r623 : Refuted 25 s623 :=
  refuted_of_run p623 nil
theorem r624 : Refuted 25 s624 :=
  refuted_of_run p624 nil
theorem r625 : Refuted 25 s625 :=
  refuted_of_run p625 nil
theorem r626 : Refuted 25 s626 :=
  refuted_of_run p626 nil
theorem r627 : Refuted 25 s627 :=
  refuted_of_run p627 nil
theorem r628 : Refuted 25 s628 :=
  refuted_of_run p628 nil
theorem r629 : Refuted 25 s629 :=
  refuted_of_run p629 (cons r616 (cons r617 (cons r618 (cons r619 (cons r620 (cons r621 (cons r622
  (cons r623 (cons r624 (cons r625 (cons r626 (cons r627 (cons r628 nil)))))))))))))
theorem r630 : Refuted 25 s630 :=
  refuted_of_run p630 (cons r613 (cons r615 (cons r629 nil)))
theorem r631 : Refuted 25 s631 :=
  refuted_of_run p631 nil
theorem r632 : Refuted 25 s632 :=
  refuted_of_run p632 nil
theorem r633 : Refuted 25 s633 :=
  refuted_of_run p633 (cons r632 nil)
theorem r634 : Refuted 25 s634 :=
  refuted_of_run p634 nil
theorem r635 : Refuted 25 s635 :=
  refuted_of_run p635 nil
theorem r636 : Refuted 25 s636 :=
  refuted_of_run p636 nil
theorem r637 : Refuted 25 s637 :=
  refuted_of_run p637 nil
theorem r638 : Refuted 25 s638 :=
  refuted_of_run p638 (cons r633 (cons r634 (cons r635 (cons r636 (cons r637 nil)))))
theorem r639 : Refuted 25 s639 :=
  refuted_of_run p639 (cons r538 (cons r539 (cons r540 (cons r541 (cons r542 (cons r543 (cons r544
  (cons r545 (cons r546 (cons r571 (cons r572 (cons r612 (cons r630 (cons r631 (cons r638
  nil)))))))))))))))
theorem r640 : Refuted 25 s640 :=
  refuted_of_run p640 nil
theorem r641 : Refuted 25 s641 :=
  refuted_of_run p641 nil
theorem r642 : Refuted 25 s642 :=
  refuted_of_run p642 nil
theorem r643 : Refuted 25 s643 :=
  refuted_of_run p643 nil
theorem r644 : Refuted 25 s644 :=
  refuted_of_run p644 nil
theorem r645 : Refuted 25 s645 :=
  refuted_of_run p645 (cons r643 (cons r644 nil))
theorem r646 : Refuted 25 s646 :=
  refuted_of_run p646 (cons r641 (cons r642 (cons r645 nil)))
theorem r647 : Refuted 25 s647 :=
  refuted_of_run p647 nil
theorem r648 : Refuted 25 s648 :=
  refuted_of_run p648 nil
theorem r649 : Refuted 25 s649 :=
  refuted_of_run p649 nil
theorem r650 : Refuted 25 s650 :=
  refuted_of_run p650 nil
theorem r651 : Refuted 25 s651 :=
  refuted_of_run p651 (cons r649 (cons r650 nil))
theorem r652 : Refuted 25 s652 :=
  refuted_of_run p652 (cons r651 nil)
theorem r653 : Refuted 25 s653 :=
  refuted_of_run p653 nil
theorem r654 : Refuted 25 s654 :=
  refuted_of_run p654 nil
theorem r655 : Refuted 25 s655 :=
  refuted_of_run p655 (cons r654 nil)
theorem r656 : Refuted 25 s656 :=
  refuted_of_run p656 (cons r652 (cons r653 (cons r655 nil)))
theorem r657 : Refuted 25 s657 :=
  refuted_of_run p657 nil
theorem r658 : Refuted 25 s658 :=
  refuted_of_run p658 (cons r657 nil)
theorem r659 : Refuted 25 s659 :=
  refuted_of_run p659 nil
theorem r660 : Refuted 25 s660 :=
  refuted_of_run p660 (cons r639 (cons r640 (cons r646 (cons r647 (cons r648 (cons r656 (cons r658
  (cons r659 nil))))))))
theorem r661 : Refuted 25 s661 :=
  refuted_of_run p661 nil
theorem r662 : Refuted 25 s662 :=
  refuted_of_run p662 (cons r661 nil)
theorem r663 : Refuted 25 s663 :=
  refuted_of_run p663 (cons r662 nil)
theorem r664 : Refuted 25 s664 :=
  refuted_of_run p664 nil
theorem r665 : Refuted 25 s665 :=
  refuted_of_run p665 nil
theorem r666 : Refuted 25 s666 :=
  refuted_of_run p666 nil
theorem r667 : Refuted 25 s667 :=
  refuted_of_run p667 nil
theorem r668 : Refuted 25 s668 :=
  refuted_of_run p668 (cons r664 (cons r665 (cons r666 (cons r667 nil))))
theorem r669 : Refuted 25 s669 :=
  refuted_of_run p669 (cons r668 nil)
theorem r670 : Refuted 25 s670 :=
  refuted_of_run p670 nil
theorem r671 : Refuted 25 s671 :=
  refuted_of_run p671 (cons r670 nil)
theorem r672 : Refuted 25 s672 :=
  refuted_of_run p672 (cons r671 nil)
theorem r673 : Refuted 25 s673 :=
  refuted_of_run p673 nil
theorem r674 : Refuted 25 s674 :=
  refuted_of_run p674 (cons r673 nil)
theorem r675 : Refuted 25 s675 :=
  refuted_of_run p675 (cons r674 nil)
theorem r676 : Refuted 25 s676 :=
  refuted_of_run p676 nil
theorem r677 : Refuted 25 s677 :=
  refuted_of_run p677 (cons r676 nil)
theorem r678 : Refuted 25 s678 :=
  refuted_of_run p678 (cons r677 nil)
theorem r679 : Refuted 25 s679 :=
  refuted_of_run p679 nil
theorem r680 : Refuted 25 s680 :=
  refuted_of_run p680 (cons r679 nil)
theorem r681 : Refuted 25 s681 :=
  refuted_of_run p681 nil
theorem r682 : Refuted 25 s682 :=
  refuted_of_run p682 nil
theorem r683 : Refuted 25 s683 :=
  refuted_of_run p683 nil
theorem r684 : Refuted 25 s684 :=
  refuted_of_run p684 (cons r683 nil)
theorem r685 : Refuted 25 s685 :=
  refuted_of_run p685 nil
theorem r686 : Refuted 25 s686 :=
  refuted_of_run p686 nil
theorem r687 : Refuted 25 s687 :=
  refuted_of_run p687 (cons r686 nil)
theorem r688 : Refuted 25 s688 :=
  refuted_of_run p688 nil
theorem r689 : Refuted 25 s689 :=
  refuted_of_run p689 nil
theorem r690 : Refuted 25 s690 :=
  refuted_of_run p690 nil
theorem r691 : Refuted 25 s691 :=
  refuted_of_run p691 nil
theorem r692 : Refuted 25 s692 :=
  refuted_of_run p692 nil
theorem r693 : Refuted 25 s693 :=
  refuted_of_run p693 (cons r680 (cons r681 (cons r682 (cons r684 (cons r685 (cons r687 (cons r688
  (cons r689 (cons r690 (cons r691 (cons r692 nil)))))))))))
theorem r694 : Refuted 25 s694 :=
  refuted_of_run p694 nil
theorem r695 : Refuted 25 s695 :=
  refuted_of_run p695 nil
theorem r696 : Refuted 25 s696 :=
  refuted_of_run p696 nil
theorem r697 : Refuted 25 s697 :=
  refuted_of_run p697 (cons r696 nil)
theorem r698 : Refuted 25 s698 :=
  refuted_of_run p698 (cons r697 nil)
theorem r699 : Refuted 25 s699 :=
  refuted_of_run p699 nil
theorem r700 : Refuted 25 s700 :=
  refuted_of_run p700 nil
theorem r701 : Refuted 25 s701 :=
  refuted_of_run p701 (cons r700 nil)
theorem r702 : Refuted 25 s702 :=
  refuted_of_run p702 nil
theorem r703 : Refuted 25 s703 :=
  refuted_of_run p703 (cons r702 nil)
theorem r704 : Refuted 25 s704 :=
  refuted_of_run p704 nil
theorem r705 : Refuted 25 s705 :=
  refuted_of_run p705 (cons r699 (cons r701 (cons r703 (cons r704 nil))))
theorem r706 : Refuted 25 s706 :=
  refuted_of_run p706 nil
theorem r707 : Refuted 25 s707 :=
  refuted_of_run p707 nil
theorem r708 : Refuted 25 s708 :=
  refuted_of_run p708 nil
theorem r709 : Refuted 25 s709 :=
  refuted_of_run p709 (cons r707 (cons r708 nil))
theorem r710 : Refuted 25 s710 :=
  refuted_of_run p710 nil
theorem r711 : Refuted 25 s711 :=
  refuted_of_run p711 nil
theorem r712 : Refuted 25 s712 :=
  refuted_of_run p712 (cons r710 (cons r711 nil))
theorem r713 : Refuted 25 s713 :=
  refuted_of_run p713 (cons r712 nil)
theorem r714 : Refuted 25 s714 :=
  refuted_of_run p714 nil
theorem r715 : Refuted 25 s715 :=
  refuted_of_run p715 (cons r714 nil)
theorem r716 : Refuted 25 s716 :=
  refuted_of_run p716 (cons r709 (cons r713 (cons r715 nil)))
theorem r717 : Refuted 25 s717 :=
  refuted_of_run p717 nil
theorem r718 : Refuted 25 s718 :=
  refuted_of_run p718 nil
theorem r719 : Refuted 25 s719 :=
  refuted_of_run p719 nil
theorem r720 : Refuted 25 s720 :=
  refuted_of_run p720 nil
theorem r721 : Refuted 25 s721 :=
  refuted_of_run p721 (cons r694 (cons r695 (cons r698 (cons r705 (cons r706 (cons r716 (cons r717
  (cons r718 (cons r719 (cons r720 nil))))))))))
theorem r722 : Refuted 25 s722 :=
  refuted_of_run p722 (cons r721 nil)
theorem r723 : Refuted 25 s723 :=
  refuted_of_run p723 nil
theorem r724 : Refuted 25 s724 :=
  refuted_of_run p724 nil
theorem r725 : Refuted 25 s725 :=
  refuted_of_run p725 nil
theorem r726 : Refuted 25 s726 :=
  refuted_of_run p726 nil
theorem r727 : Refuted 25 s727 :=
  refuted_of_run p727 nil
theorem r728 : Refuted 25 s728 :=
  refuted_of_run p728 nil
theorem r729 : Refuted 25 s729 :=
  refuted_of_run p729 nil
theorem r730 : Refuted 25 s730 :=
  refuted_of_run p730 (cons r729 nil)
theorem r731 : Refuted 25 s731 :=
  refuted_of_run p731 (cons r730 nil)
theorem r732 : Refuted 25 s732 :=
  refuted_of_run p732 (cons r731 nil)
theorem r733 : Refuted 25 s733 :=
  refuted_of_run p733 nil
theorem r734 : Refuted 25 s734 :=
  refuted_of_run p734 nil
theorem r735 : Refuted 25 s735 :=
  refuted_of_run p735 (cons r733 (cons r734 nil))
theorem r736 : Refuted 25 s736 :=
  refuted_of_run p736 (cons r735 nil)
theorem r737 : Refuted 25 s737 :=
  refuted_of_run p737 nil
theorem r738 : Refuted 25 s738 :=
  refuted_of_run p738 nil
theorem r739 : Refuted 25 s739 :=
  refuted_of_run p739 nil
theorem r740 : Refuted 25 s740 :=
  refuted_of_run p740 nil
theorem r741 : Refuted 25 s741 :=
  refuted_of_run p741 (cons r737 (cons r738 (cons r739 (cons r740 nil))))
theorem r742 : Refuted 25 s742 :=
  refuted_of_run p742 (cons r741 nil)
theorem r743 : Refuted 25 s743 :=
  refuted_of_run p743 (cons r397 (cons r399 (cons r433 (cons r434 (cons r498 (cons r499 (cons r500
  (cons r501 (cons r502 (cons r507 (cons r660 (cons r663 (cons r669 (cons r672 (cons r675 (cons
  r678 (cons r693 (cons r722 (cons r723 (cons r724 (cons r725 (cons r726 (cons r727 (cons r728
  (cons r732 (cons r736 (cons r742 nil)))))))))))))))))))))))))))
theorem r744 : Refuted 25 s744 :=
  refuted_of_run p744 nil
theorem r745 : Refuted 25 s745 :=
  refuted_of_run p745 nil
theorem r746 : Refuted 25 s746 :=
  refuted_of_run p746 nil
theorem r747 : Refuted 25 s747 :=
  refuted_of_run p747 (cons r745 (cons r746 nil))
theorem r748 : Refuted 25 s748 :=
  refuted_of_run p748 nil
theorem r749 : Refuted 25 s749 :=
  refuted_of_run p749 nil
theorem r750 : Refuted 25 s750 :=
  refuted_of_run p750 nil
theorem r751 : Refuted 25 s751 :=
  refuted_of_run p751 nil
theorem r752 : Refuted 25 s752 :=
  refuted_of_run p752 nil
theorem r753 : Refuted 25 s753 :=
  refuted_of_run p753 nil
theorem r754 : Refuted 25 s754 :=
  refuted_of_run p754 (cons r750 (cons r751 (cons r752 (cons r753 nil))))
theorem r755 : Refuted 25 s755 :=
  refuted_of_run p755 nil
theorem r756 : Refuted 25 s756 :=
  refuted_of_run p756 (cons r754 (cons r755 nil))
theorem r757 : Refuted 25 s757 :=
  refuted_of_run p757 nil
theorem r758 : Refuted 25 s758 :=
  refuted_of_run p758 nil
theorem r759 : Refuted 25 s759 :=
  refuted_of_run p759 nil
theorem r760 : Refuted 25 s760 :=
  refuted_of_run p760 nil
theorem r761 : Refuted 25 s761 :=
  refuted_of_run p761 nil
theorem r762 : Refuted 25 s762 :=
  refuted_of_run p762 nil
theorem r763 : Refuted 25 s763 :=
  refuted_of_run p763 nil
theorem r764 : Refuted 25 s764 :=
  refuted_of_run p764 nil
theorem r765 : Refuted 25 s765 :=
  refuted_of_run p765 nil
theorem r766 : Refuted 25 s766 :=
  refuted_of_run p766 nil
theorem r767 : Refuted 25 s767 :=
  refuted_of_run p767 nil
theorem r768 : Refuted 25 s768 :=
  refuted_of_run p768 nil
theorem r769 : Refuted 25 s769 :=
  refuted_of_run p769 nil
theorem r770 : Refuted 25 s770 :=
  refuted_of_run p770 (cons r769 nil)
theorem r771 : Refuted 25 s771 :=
  refuted_of_run p771 nil
theorem r772 : Refuted 25 s772 :=
  refuted_of_run p772 (cons r771 nil)
theorem r773 : Refuted 25 s773 :=
  refuted_of_run p773 nil
theorem r774 : Refuted 25 s774 :=
  refuted_of_run p774 nil
theorem r775 : Refuted 25 s775 :=
  refuted_of_run p775 (cons r773 (cons r774 nil))
theorem r776 : Refuted 25 s776 :=
  refuted_of_run p776 (cons r772 (cons r775 nil))
theorem r777 : Refuted 25 s777 :=
  refuted_of_run p777 nil
theorem r778 : Refuted 25 s778 :=
  refuted_of_run p778 nil
theorem r779 : Refuted 25 s779 :=
  refuted_of_run p779 (cons r770 (cons r776 (cons r777 (cons r778 nil))))
theorem r780 : Refuted 25 s780 :=
  refuted_of_run p780 nil
theorem r781 : Refuted 25 s781 :=
  refuted_of_run p781 nil
theorem r782 : Refuted 25 s782 :=
  refuted_of_run p782 (cons r779 (cons r780 (cons r781 nil)))
theorem r783 : Refuted 25 s783 :=
  refuted_of_run p783 nil
theorem r784 : Refuted 25 s784 :=
  refuted_of_run p784 nil
theorem r785 : Refuted 25 s785 :=
  refuted_of_run p785 nil
theorem r786 : Refuted 25 s786 :=
  refuted_of_run p786 nil
theorem r787 : Refuted 25 s787 :=
  refuted_of_run p787 nil
theorem r788 : Refuted 25 s788 :=
  refuted_of_run p788 nil
theorem r789 : Refuted 25 s789 :=
  refuted_of_run p789 nil
theorem r790 : Refuted 25 s790 :=
  refuted_of_run p790 nil
theorem r791 : Refuted 25 s791 :=
  refuted_of_run p791 nil
theorem r792 : Refuted 25 s792 :=
  refuted_of_run p792 nil
theorem r793 : Refuted 25 s793 :=
  refuted_of_run p793 (cons r744 (cons r747 (cons r748 (cons r749 (cons r756 (cons r757 (cons r758
  (cons r759 (cons r760 (cons r761 (cons r762 (cons r763 (cons r764 (cons r765 (cons r766 (cons
  r767 (cons r768 (cons r782 (cons r783 (cons r784 (cons r785 (cons r786 (cons r787 (cons r788
  (cons r789 (cons r790 (cons r791 (cons r792 nil))))))))))))))))))))))))))))
theorem r794 : Refuted 25 s794 :=
  refuted_of_run p794 nil
theorem r795 : Refuted 25 s795 :=
  refuted_of_run p795 (cons r793 (cons r794 nil))
theorem r796 : Refuted 25 s796 :=
  refuted_of_run p796 nil
theorem r797 : Refuted 25 s797 :=
  refuted_of_run p797 nil
theorem r798 : Refuted 25 s798 :=
  refuted_of_run p798 nil
theorem r799 : Refuted 25 s799 :=
  refuted_of_run p799 nil
theorem r800 : Refuted 25 s800 :=
  refuted_of_run p800 (cons r799 nil)
theorem r801 : Refuted 25 s801 :=
  refuted_of_run p801 nil
theorem r802 : Refuted 25 s802 :=
  refuted_of_run p802 (cons r801 nil)
theorem r803 : Refuted 25 s803 :=
  refuted_of_run p803 nil
theorem r804 : Refuted 25 s804 :=
  refuted_of_run p804 nil
theorem r805 : Refuted 25 s805 :=
  refuted_of_run p805 (cons r804 nil)
theorem r806 : Refuted 25 s806 :=
  refuted_of_run p806 nil
theorem r807 : Refuted 25 s807 :=
  refuted_of_run p807 nil
theorem r808 : Refuted 25 s808 :=
  refuted_of_run p808 nil
theorem r809 : Refuted 25 s809 :=
  refuted_of_run p809 nil
theorem r810 : Refuted 25 s810 :=
  refuted_of_run p810 (cons r808 (cons r809 nil))
theorem r811 : Refuted 25 s811 :=
  refuted_of_run p811 (cons r810 nil)
theorem r812 : Refuted 25 s812 :=
  refuted_of_run p812 nil
theorem r813 : Refuted 25 s813 :=
  refuted_of_run p813 (cons r812 nil)
theorem r814 : Refuted 25 s814 :=
  refuted_of_run p814 nil
theorem r815 : Refuted 25 s815 :=
  refuted_of_run p815 (cons r813 (cons r814 nil))
theorem r816 : Refuted 25 s816 :=
  refuted_of_run p816 nil
theorem r817 : Refuted 25 s817 :=
  refuted_of_run p817 (cons r816 nil)
theorem r818 : Refuted 25 s818 :=
  refuted_of_run p818 nil
theorem r819 : Refuted 25 s819 :=
  refuted_of_run p819 (cons r818 nil)
theorem r820 : Refuted 25 s820 :=
  refuted_of_run p820 nil
theorem r821 : Refuted 25 s821 :=
  refuted_of_run p821 nil
theorem r822 : Refuted 25 s822 :=
  refuted_of_run p822 nil
theorem r823 : Refuted 25 s823 :=
  refuted_of_run p823 (cons r822 nil)
theorem r824 : Refuted 25 s824 :=
  refuted_of_run p824 (cons r823 nil)
theorem r825 : Refuted 25 s825 :=
  refuted_of_run p825 (cons r820 (cons r821 (cons r824 nil)))
theorem r826 : Refuted 25 s826 :=
  refuted_of_run p826 nil
theorem r827 : Refuted 25 s827 :=
  refuted_of_run p827 nil
theorem r828 : Refuted 25 s828 :=
  refuted_of_run p828 nil
theorem r829 : Refuted 25 s829 :=
  refuted_of_run p829 (cons r827 (cons r828 nil))
theorem r830 : Refuted 25 s830 :=
  refuted_of_run p830 nil
theorem r831 : Refuted 25 s831 :=
  refuted_of_run p831 nil
theorem r832 : Refuted 25 s832 :=
  refuted_of_run p832 nil
theorem r833 : Refuted 25 s833 :=
  refuted_of_run p833 nil
theorem r834 : Refuted 25 s834 :=
  refuted_of_run p834 nil
theorem r835 : Refuted 25 s835 :=
  refuted_of_run p835 nil
theorem r836 : Refuted 25 s836 :=
  refuted_of_run p836 nil
theorem r837 : Refuted 25 s837 :=
  refuted_of_run p837 nil
theorem r838 : Refuted 25 s838 :=
  refuted_of_run p838 nil
theorem r839 : Refuted 25 s839 :=
  refuted_of_run p839 nil
theorem r840 : Refuted 25 s840 :=
  refuted_of_run p840 (cons r838 (cons r839 nil))
theorem r841 : Refuted 25 s841 :=
  refuted_of_run p841 (cons r829 (cons r830 (cons r831 (cons r832 (cons r833 (cons r834 (cons r835
  (cons r836 (cons r837 (cons r840 nil))))))))))
theorem r842 : Refuted 25 s842 :=
  refuted_of_run p842 (cons r825 (cons r826 (cons r841 nil)))
theorem r843 : Refuted 25 s843 :=
  refuted_of_run p843 nil
theorem r844 : Refuted 25 s844 :=
  refuted_of_run p844 nil
theorem r845 : Refuted 25 s845 :=
  refuted_of_run p845 nil
theorem r846 : Refuted 25 s846 :=
  refuted_of_run p846 nil
theorem r847 : Refuted 25 s847 :=
  refuted_of_run p847 nil
theorem r848 : Refuted 25 s848 :=
  refuted_of_run p848 nil
theorem r849 : Refuted 25 s849 :=
  refuted_of_run p849 nil
theorem r850 : Refuted 25 s850 :=
  refuted_of_run p850 nil
theorem r851 : Refuted 25 s851 :=
  refuted_of_run p851 nil
theorem r852 : Refuted 25 s852 :=
  refuted_of_run p852 nil
theorem r853 : Refuted 25 s853 :=
  refuted_of_run p853 nil
theorem r854 : Refuted 25 s854 :=
  refuted_of_run p854 nil
theorem r855 : Refuted 25 s855 :=
  refuted_of_run p855 nil
theorem r856 : Refuted 25 s856 :=
  refuted_of_run p856 nil
theorem r857 : Refuted 25 s857 :=
  refuted_of_run p857 nil
theorem r858 : Refuted 25 s858 :=
  refuted_of_run p858 nil
theorem r859 : Refuted 25 s859 :=
  refuted_of_run p859 (cons r844 (cons r845 (cons r846 (cons r847 (cons r848 (cons r849 (cons r850
  (cons r851 (cons r852 (cons r853 (cons r854 (cons r855 (cons r856 (cons r857 (cons r858
  nil)))))))))))))))
theorem r860 : Refuted 25 s860 :=
  refuted_of_run p860 nil
theorem r861 : Refuted 25 s861 :=
  refuted_of_run p861 nil
theorem r862 : Refuted 25 s862 :=
  refuted_of_run p862 nil
theorem r863 : Refuted 25 s863 :=
  refuted_of_run p863 nil
theorem r864 : Refuted 25 s864 :=
  refuted_of_run p864 nil
theorem r865 : Refuted 25 s865 :=
  refuted_of_run p865 nil
theorem r866 : Refuted 25 s866 :=
  refuted_of_run p866 (cons r860 (cons r861 (cons r862 (cons r863 (cons r864 (cons r865 nil))))))
theorem r867 : Refuted 25 s867 :=
  refuted_of_run p867 nil
theorem r868 : Refuted 25 s868 :=
  refuted_of_run p868 nil
theorem r869 : Refuted 25 s869 :=
  refuted_of_run p869 (cons r868 nil)
theorem r870 : Refuted 25 s870 :=
  refuted_of_run p870 (cons r867 (cons r869 nil))
theorem r871 : Refuted 25 s871 :=
  refuted_of_run p871 (cons r870 nil)
theorem r872 : Refuted 25 s872 :=
  refuted_of_run p872 (cons r859 (cons r866 (cons r871 nil)))
theorem r873 : Refuted 25 s873 :=
  refuted_of_run p873 (cons r872 nil)
theorem r874 : Refuted 25 s874 :=
  refuted_of_run p874 nil
theorem r875 : Refuted 25 s875 :=
  refuted_of_run p875 nil
theorem r876 : Refuted 25 s876 :=
  refuted_of_run p876 nil
theorem r877 : Refuted 25 s877 :=
  refuted_of_run p877 nil
theorem r878 : Refuted 25 s878 :=
  refuted_of_run p878 nil
theorem r879 : Refuted 25 s879 :=
  refuted_of_run p879 nil
theorem r880 : Refuted 25 s880 :=
  refuted_of_run p880 nil
theorem r881 : Refuted 25 s881 :=
  refuted_of_run p881 nil
theorem r882 : Refuted 25 s882 :=
  refuted_of_run p882 nil
theorem r883 : Refuted 25 s883 :=
  refuted_of_run p883 nil
theorem r884 : Refuted 25 s884 :=
  refuted_of_run p884 nil
theorem r885 : Refuted 25 s885 :=
  refuted_of_run p885 (cons r874 (cons r875 (cons r876 (cons r877 (cons r878 (cons r879 (cons r880
  (cons r881 (cons r882 (cons r883 (cons r884 nil)))))))))))
theorem r886 : Refuted 25 s886 :=
  refuted_of_run p886 nil
theorem r887 : Refuted 25 s887 :=
  refuted_of_run p887 nil
theorem r888 : Refuted 25 s888 :=
  refuted_of_run p888 nil
theorem r889 : Refuted 25 s889 :=
  refuted_of_run p889 nil
theorem r890 : Refuted 25 s890 :=
  refuted_of_run p890 nil
theorem r891 : Refuted 25 s891 :=
  refuted_of_run p891 nil
theorem r892 : Refuted 25 s892 :=
  refuted_of_run p892 nil
theorem r893 : Refuted 25 s893 :=
  refuted_of_run p893 nil
theorem r894 : Refuted 25 s894 :=
  refuted_of_run p894 nil
theorem r895 : Refuted 25 s895 :=
  refuted_of_run p895 nil
theorem r896 : Refuted 25 s896 :=
  refuted_of_run p896 nil
theorem r897 : Refuted 25 s897 :=
  refuted_of_run p897 nil
theorem r898 : Refuted 25 s898 :=
  refuted_of_run p898 nil
theorem r899 : Refuted 25 s899 :=
  refuted_of_run p899 nil
theorem r900 : Refuted 25 s900 :=
  refuted_of_run p900 nil
theorem r901 : Refuted 25 s901 :=
  refuted_of_run p901 nil
theorem r902 : Refuted 25 s902 :=
  refuted_of_run p902 (cons r887 (cons r888 (cons r889 (cons r890 (cons r891 (cons r892 (cons r893
  (cons r894 (cons r895 (cons r896 (cons r897 (cons r898 (cons r899 (cons r900 (cons r901
  nil)))))))))))))))
theorem r903 : Refuted 25 s903 :=
  refuted_of_run p903 (cons r885 (cons r886 (cons r902 nil)))
theorem r904 : Refuted 25 s904 :=
  refuted_of_run p904 (cons r903 nil)
theorem r905 : Refuted 25 s905 :=
  refuted_of_run p905 nil
theorem r906 : Refuted 25 s906 :=
  refuted_of_run p906 nil
theorem r907 : Refuted 25 s907 :=
  refuted_of_run p907 nil
theorem r908 : Refuted 25 s908 :=
  refuted_of_run p908 nil
theorem r909 : Refuted 25 s909 :=
  refuted_of_run p909 nil
theorem r910 : Refuted 25 s910 :=
  refuted_of_run p910 nil
theorem r911 : Refuted 25 s911 :=
  refuted_of_run p911 nil
theorem r912 : Refuted 25 s912 :=
  refuted_of_run p912 nil
theorem r913 : Refuted 25 s913 :=
  refuted_of_run p913 nil
theorem r914 : Refuted 25 s914 :=
  refuted_of_run p914 nil
theorem r915 : Refuted 25 s915 :=
  refuted_of_run p915 nil
theorem r916 : Refuted 25 s916 :=
  refuted_of_run p916 (cons r905 (cons r906 (cons r907 (cons r908 (cons r909 (cons r910 (cons r911
  (cons r912 (cons r913 (cons r914 (cons r915 nil)))))))))))
theorem r917 : Refuted 25 s917 :=
  refuted_of_run p917 nil
theorem r918 : Refuted 25 s918 :=
  refuted_of_run p918 nil
theorem r919 : Refuted 25 s919 :=
  refuted_of_run p919 nil
theorem r920 : Refuted 25 s920 :=
  refuted_of_run p920 nil
theorem r921 : Refuted 25 s921 :=
  refuted_of_run p921 nil
theorem r922 : Refuted 25 s922 :=
  refuted_of_run p922 nil
theorem r923 : Refuted 25 s923 :=
  refuted_of_run p923 nil
theorem r924 : Refuted 25 s924 :=
  refuted_of_run p924 nil
theorem r925 : Refuted 25 s925 :=
  refuted_of_run p925 nil
theorem r926 : Refuted 25 s926 :=
  refuted_of_run p926 nil
theorem r927 : Refuted 25 s927 :=
  refuted_of_run p927 nil
theorem r928 : Refuted 25 s928 :=
  refuted_of_run p928 nil
theorem r929 : Refuted 25 s929 :=
  refuted_of_run p929 (cons r917 (cons r918 (cons r919 (cons r920 (cons r921 (cons r922 (cons r923
  (cons r924 (cons r925 (cons r926 (cons r927 (cons r928 nil))))))))))))
theorem r930 : Refuted 25 s930 :=
  refuted_of_run p930 nil
theorem r931 : Refuted 25 s931 :=
  refuted_of_run p931 nil
theorem r932 : Refuted 25 s932 :=
  refuted_of_run p932 nil
theorem r933 : Refuted 25 s933 :=
  refuted_of_run p933 nil
theorem r934 : Refuted 25 s934 :=
  refuted_of_run p934 nil
theorem r935 : Refuted 25 s935 :=
  refuted_of_run p935 nil
theorem r936 : Refuted 25 s936 :=
  refuted_of_run p936 nil
theorem r937 : Refuted 25 s937 :=
  refuted_of_run p937 (cons r930 (cons r931 (cons r932 (cons r933 (cons r934 (cons r935 (cons r936
  nil)))))))
theorem r938 : Refuted 25 s938 :=
  refuted_of_run p938 nil
theorem r939 : Refuted 25 s939 :=
  refuted_of_run p939 nil
theorem r940 : Refuted 25 s940 :=
  refuted_of_run p940 (cons r939 nil)
theorem r941 : Refuted 25 s941 :=
  refuted_of_run p941 nil
theorem r942 : Refuted 25 s942 :=
  refuted_of_run p942 nil
theorem r943 : Refuted 25 s943 :=
  refuted_of_run p943 (cons r941 (cons r942 nil))
theorem r944 : Refuted 25 s944 :=
  refuted_of_run p944 nil
theorem r945 : Refuted 25 s945 :=
  refuted_of_run p945 nil
theorem r946 : Refuted 25 s946 :=
  refuted_of_run p946 nil
theorem r947 : Refuted 25 s947 :=
  refuted_of_run p947 nil
theorem r948 : Refuted 25 s948 :=
  refuted_of_run p948 nil
theorem r949 : Refuted 25 s949 :=
  refuted_of_run p949 nil
theorem r950 : Refuted 25 s950 :=
  refuted_of_run p950 nil
theorem r951 : Refuted 25 s951 :=
  refuted_of_run p951 nil
theorem r952 : Refuted 25 s952 :=
  refuted_of_run p952 nil
theorem r953 : Refuted 25 s953 :=
  refuted_of_run p953 nil
theorem r954 : Refuted 25 s954 :=
  refuted_of_run p954 nil
theorem r955 : Refuted 25 s955 :=
  refuted_of_run p955 nil
theorem r956 : Refuted 25 s956 :=
  refuted_of_run p956 nil
theorem r957 : Refuted 25 s957 :=
  refuted_of_run p957 nil
theorem r958 : Refuted 25 s958 :=
  refuted_of_run p958 nil
theorem r959 : Refuted 25 s959 :=
  refuted_of_run p959 nil
theorem r960 : Refuted 25 s960 :=
  refuted_of_run p960 nil
theorem r961 : Refuted 25 s961 :=
  refuted_of_run p961 nil
theorem r962 : Refuted 25 s962 :=
  refuted_of_run p962 nil
theorem r963 : Refuted 25 s963 :=
  refuted_of_run p963 nil
theorem r964 : Refuted 25 s964 :=
  refuted_of_run p964 nil
theorem r965 : Refuted 25 s965 :=
  refuted_of_run p965 nil
theorem r966 : Refuted 25 s966 :=
  refuted_of_run p966 nil
theorem r967 : Refuted 25 s967 :=
  refuted_of_run p967 nil
theorem r968 : Refuted 25 s968 :=
  refuted_of_run p968 nil
theorem r969 : Refuted 25 s969 :=
  refuted_of_run p969 nil
theorem r970 : Refuted 25 s970 :=
  refuted_of_run p970 nil
theorem r971 : Refuted 25 s971 :=
  refuted_of_run p971 nil
theorem r972 : Refuted 25 s972 :=
  refuted_of_run p972 nil
theorem r973 : Refuted 25 s973 :=
  refuted_of_run p973 nil
theorem r974 : Refuted 25 s974 :=
  refuted_of_run p974 nil
theorem r975 : Refuted 25 s975 :=
  refuted_of_run p975 nil
theorem r976 : Refuted 25 s976 :=
  refuted_of_run p976 (cons r973 (cons r974 (cons r975 nil)))
theorem r977 : Refuted 25 s977 :=
  refuted_of_run p977 (cons r976 nil)
theorem r978 : Refuted 25 s978 :=
  refuted_of_run p978 nil
theorem r979 : Refuted 25 s979 :=
  refuted_of_run p979 nil
theorem r980 : Refuted 25 s980 :=
  refuted_of_run p980 nil
theorem r981 : Refuted 25 s981 :=
  refuted_of_run p981 (cons r938 (cons r940 (cons r943 (cons r944 (cons r945 (cons r946 (cons r947
  (cons r948 (cons r949 (cons r950 (cons r951 (cons r952 (cons r953 (cons r954 (cons r955 (cons
  r956 (cons r957 (cons r958 (cons r959 (cons r960 (cons r961 (cons r962 (cons r963 (cons r964
  (cons r965 (cons r966 (cons r967 (cons r968 (cons r969 (cons r970 (cons r971 (cons r972 (cons
  r977 (cons r978 (cons r979 (cons r980 nil))))))))))))))))))))))))))))))))))))
theorem r982 : Refuted 25 s982 :=
  refuted_of_run p982 (cons r981 nil)
theorem r983 : Refuted 25 s983 :=
  refuted_of_run p983 nil
theorem r984 : Refuted 25 s984 :=
  refuted_of_run p984 nil
theorem r985 : Refuted 25 s985 :=
  refuted_of_run p985 nil
theorem r986 : Refuted 25 s986 :=
  refuted_of_run p986 (cons r983 (cons r984 (cons r985 nil)))
theorem r987 : Refuted 25 s987 :=
  refuted_of_run p987 (cons r986 nil)
theorem r988 : Refuted 25 s988 :=
  refuted_of_run p988 (cons r916 (cons r929 (cons r937 (cons r982 (cons r987 nil)))))
theorem r989 : Refuted 25 s989 :=
  refuted_of_run p989 (cons r988 nil)
theorem r990 : Refuted 25 s990 :=
  refuted_of_run p990 (cons r873 (cons r904 (cons r989 nil)))
theorem r991 : Refuted 25 s991 :=
  refuted_of_run p991 nil
theorem r992 : Refuted 25 s992 :=
  refuted_of_run p992 nil
theorem r993 : Refuted 25 s993 :=
  refuted_of_run p993 (cons r992 nil)
theorem r994 : Refuted 25 s994 :=
  refuted_of_run p994 nil
theorem r995 : Refuted 25 s995 :=
  refuted_of_run p995 (cons r994 nil)
theorem r996 : Refuted 25 s996 :=
  refuted_of_run p996 nil
theorem r997 : Refuted 25 s997 :=
  refuted_of_run p997 (cons r996 nil)
theorem r998 : Refuted 25 s998 :=
  refuted_of_run p998 (cons r997 nil)
theorem r999 : Refuted 25 s999 :=
  refuted_of_run p999 nil
theorem r1000 : Refuted 25 s1000 :=
  refuted_of_run p1000 (cons r999 nil)
theorem r1001 : Refuted 25 s1001 :=
  refuted_of_run p1001 (cons r1000 nil)
theorem r1002 : Refuted 25 s1002 :=
  refuted_of_run p1002 (cons r993 (cons r995 (cons r998 (cons r1001 nil))))
theorem r1003 : Refuted 25 s1003 :=
  refuted_of_run p1003 nil
theorem r1004 : Refuted 25 s1004 :=
  refuted_of_run p1004 (cons r1002 (cons r1003 nil))
theorem r1005 : Refuted 25 s1005 :=
  refuted_of_run p1005 nil
theorem r1006 : Refuted 25 s1006 :=
  refuted_of_run p1006 nil
theorem r1007 : Refuted 25 s1007 :=
  refuted_of_run p1007 nil
theorem r1008 : Refuted 25 s1008 :=
  refuted_of_run p1008 (cons r1007 nil)
theorem r1009 : Refuted 25 s1009 :=
  refuted_of_run p1009 (cons r1006 (cons r1008 nil))
theorem r1010 : Refuted 25 s1010 :=
  refuted_of_run p1010 nil
theorem r1011 : Refuted 25 s1011 :=
  refuted_of_run p1011 nil
theorem r1012 : Refuted 25 s1012 :=
  refuted_of_run p1012 nil
theorem r1013 : Refuted 25 s1013 :=
  refuted_of_run p1013 nil
theorem r1014 : Refuted 25 s1014 :=
  refuted_of_run p1014 nil
theorem r1015 : Refuted 25 s1015 :=
  refuted_of_run p1015 nil
theorem r1016 : Refuted 25 s1016 :=
  refuted_of_run p1016 nil
theorem r1017 : Refuted 25 s1017 :=
  refuted_of_run p1017 nil
theorem r1018 : Refuted 25 s1018 :=
  refuted_of_run p1018 nil
theorem r1019 : Refuted 25 s1019 :=
  refuted_of_run p1019 nil
theorem r1020 : Refuted 25 s1020 :=
  refuted_of_run p1020 nil
theorem r1021 : Refuted 25 s1021 :=
  refuted_of_run p1021 nil
theorem r1022 : Refuted 25 s1022 :=
  refuted_of_run p1022 nil
theorem r1023 : Refuted 25 s1023 :=
  refuted_of_run p1023 nil
theorem r1024 : Refuted 25 s1024 :=
  refuted_of_run p1024 nil
theorem r1025 : Refuted 25 s1025 :=
  refuted_of_run p1025 (cons r1009 (cons r1010 (cons r1011 (cons r1012 (cons r1013 (cons r1014
  (cons r1015 (cons r1016 (cons r1017 (cons r1018 (cons r1019 (cons r1020 (cons r1021 (cons r1022
  (cons r1023 (cons r1024 nil))))))))))))))))
theorem r1026 : Refuted 25 s1026 :=
  refuted_of_run p1026 (cons r1025 nil)
theorem r1027 : Refuted 25 s1027 :=
  refuted_of_run p1027 nil
theorem r1028 : Refuted 25 s1028 :=
  refuted_of_run p1028 nil
theorem r1029 : Refuted 25 s1029 :=
  refuted_of_run p1029 nil
theorem r1030 : Refuted 25 s1030 :=
  refuted_of_run p1030 nil
theorem r1031 : Refuted 25 s1031 :=
  refuted_of_run p1031 nil
theorem r1032 : Refuted 25 s1032 :=
  refuted_of_run p1032 nil
theorem r1033 : Refuted 25 s1033 :=
  refuted_of_run p1033 nil
theorem r1034 : Refuted 25 s1034 :=
  refuted_of_run p1034 nil
theorem r1035 : Refuted 25 s1035 :=
  refuted_of_run p1035 nil
theorem r1036 : Refuted 25 s1036 :=
  refuted_of_run p1036 nil
theorem r1037 : Refuted 25 s1037 :=
  refuted_of_run p1037 nil
theorem r1038 : Refuted 25 s1038 :=
  refuted_of_run p1038 nil
theorem r1039 : Refuted 25 s1039 :=
  refuted_of_run p1039 nil
theorem r1040 : Refuted 25 s1040 :=
  refuted_of_run p1040 nil
theorem r1041 : Refuted 25 s1041 :=
  refuted_of_run p1041 nil
theorem r1042 : Refuted 25 s1042 :=
  refuted_of_run p1042 nil
theorem r1043 : Refuted 25 s1043 :=
  refuted_of_run p1043 nil
theorem r1044 : Refuted 25 s1044 :=
  refuted_of_run p1044 nil
theorem r1045 : Refuted 25 s1045 :=
  refuted_of_run p1045 (cons r1027 (cons r1028 (cons r1029 (cons r1030 (cons r1031 (cons r1032
  (cons r1033 (cons r1034 (cons r1035 (cons r1036 (cons r1037 (cons r1038 (cons r1039 (cons r1040
  (cons r1041 (cons r1042 (cons r1043 (cons r1044 nil))))))))))))))))))
theorem r1046 : Refuted 25 s1046 :=
  refuted_of_run p1046 (cons r1045 nil)
theorem r1047 : Refuted 25 s1047 :=
  refuted_of_run p1047 nil
theorem r1048 : Refuted 25 s1048 :=
  refuted_of_run p1048 (cons r1047 nil)
theorem r1049 : Refuted 25 s1049 :=
  refuted_of_run p1049 nil
theorem r1050 : Refuted 25 s1050 :=
  refuted_of_run p1050 nil
theorem r1051 : Refuted 25 s1051 :=
  refuted_of_run p1051 nil
theorem r1052 : Refuted 25 s1052 :=
  refuted_of_run p1052 (cons r1050 (cons r1051 nil))
theorem r1053 : Refuted 25 s1053 :=
  refuted_of_run p1053 (cons r1049 (cons r1052 nil))
theorem r1054 : Refuted 25 s1054 :=
  refuted_of_run p1054 nil
theorem r1055 : Refuted 25 s1055 :=
  refuted_of_run p1055 nil
theorem r1056 : Refuted 25 s1056 :=
  refuted_of_run p1056 nil
theorem r1057 : Refuted 25 s1057 :=
  refuted_of_run p1057 nil
theorem r1058 : Refuted 25 s1058 :=
  refuted_of_run p1058 nil
theorem r1059 : Refuted 25 s1059 :=
  refuted_of_run p1059 (cons r1057 (cons r1058 nil))
theorem r1060 : Refuted 25 s1060 :=
  refuted_of_run p1060 (cons r1054 (cons r1055 (cons r1056 (cons r1059 nil))))
theorem r1061 : Refuted 25 s1061 :=
  refuted_of_run p1061 nil
theorem r1062 : Refuted 25 s1062 :=
  refuted_of_run p1062 nil
theorem r1063 : Refuted 25 s1063 :=
  refuted_of_run p1063 nil
theorem r1064 : Refuted 25 s1064 :=
  refuted_of_run p1064 nil
theorem r1065 : Refuted 25 s1065 :=
  refuted_of_run p1065 nil
theorem r1066 : Refuted 25 s1066 :=
  refuted_of_run p1066 nil
theorem r1067 : Refuted 25 s1067 :=
  refuted_of_run p1067 nil
theorem r1068 : Refuted 25 s1068 :=
  refuted_of_run p1068 nil
theorem r1069 : Refuted 25 s1069 :=
  refuted_of_run p1069 nil
theorem r1070 : Refuted 25 s1070 :=
  refuted_of_run p1070 nil
theorem r1071 : Refuted 25 s1071 :=
  refuted_of_run p1071 nil
theorem r1072 : Refuted 25 s1072 :=
  refuted_of_run p1072 nil
theorem r1073 : Refuted 25 s1073 :=
  refuted_of_run p1073 nil
theorem r1074 : Refuted 25 s1074 :=
  refuted_of_run p1074 nil
theorem r1075 : Refuted 25 s1075 :=
  refuted_of_run p1075 nil
theorem r1076 : Refuted 25 s1076 :=
  refuted_of_run p1076 nil
theorem r1077 : Refuted 25 s1077 :=
  refuted_of_run p1077 nil
theorem r1078 : Refuted 25 s1078 :=
  refuted_of_run p1078 nil
theorem r1079 : Refuted 25 s1079 :=
  refuted_of_run p1079 nil
theorem r1080 : Refuted 25 s1080 :=
  refuted_of_run p1080 nil
theorem r1081 : Refuted 25 s1081 :=
  refuted_of_run p1081 nil
theorem r1082 : Refuted 25 s1082 :=
  refuted_of_run p1082 (cons r1048 (cons r1053 (cons r1060 (cons r1061 (cons r1062 (cons r1063
  (cons r1064 (cons r1065 (cons r1066 (cons r1067 (cons r1068 (cons r1069 (cons r1070 (cons r1071
  (cons r1072 (cons r1073 (cons r1074 (cons r1075 (cons r1076 (cons r1077 (cons r1078 (cons r1079
  (cons r1080 (cons r1081 nil))))))))))))))))))))))))
theorem r1083 : Refuted 25 s1083 :=
  refuted_of_run p1083 (cons r1082 nil)
theorem r1084 : Refuted 25 s1084 :=
  refuted_of_run p1084 nil
theorem r1085 : Refuted 25 s1085 :=
  refuted_of_run p1085 nil
theorem r1086 : Refuted 25 s1086 :=
  refuted_of_run p1086 (cons r1084 (cons r1085 nil))
theorem r1087 : Refuted 25 s1087 :=
  refuted_of_run p1087 nil
theorem r1088 : Refuted 25 s1088 :=
  refuted_of_run p1088 (cons r1087 nil)
theorem r1089 : Refuted 25 s1089 :=
  refuted_of_run p1089 nil
theorem r1090 : Refuted 25 s1090 :=
  refuted_of_run p1090 nil
theorem r1091 : Refuted 25 s1091 :=
  refuted_of_run p1091 nil
theorem r1092 : Refuted 25 s1092 :=
  refuted_of_run p1092 (cons r1091 nil)
theorem r1093 : Refuted 25 s1093 :=
  refuted_of_run p1093 nil
theorem r1094 : Refuted 25 s1094 :=
  refuted_of_run p1094 (cons r1088 (cons r1089 (cons r1090 (cons r1092 (cons r1093 nil)))))
theorem r1095 : Refuted 25 s1095 :=
  refuted_of_run p1095 (cons r1094 nil)
theorem r1096 : Refuted 25 s1096 :=
  refuted_of_run p1096 nil
theorem r1097 : Refuted 25 s1097 :=
  refuted_of_run p1097 nil
theorem r1098 : Refuted 25 s1098 :=
  refuted_of_run p1098 nil
theorem r1099 : Refuted 25 s1099 :=
  refuted_of_run p1099 nil
theorem r1100 : Refuted 25 s1100 :=
  refuted_of_run p1100 nil
theorem r1101 : Refuted 25 s1101 :=
  refuted_of_run p1101 nil
theorem r1102 : Refuted 25 s1102 :=
  refuted_of_run p1102 nil
theorem r1103 : Refuted 25 s1103 :=
  refuted_of_run p1103 (cons r1096 (cons r1097 (cons r1098 (cons r1099 (cons r1100 (cons r1101
  (cons r1102 nil)))))))
theorem r1104 : Refuted 25 s1104 :=
  refuted_of_run p1104 nil
theorem r1105 : Refuted 25 s1105 :=
  refuted_of_run p1105 nil
theorem r1106 : Refuted 25 s1106 :=
  refuted_of_run p1106 nil
theorem r1107 : Refuted 25 s1107 :=
  refuted_of_run p1107 nil
theorem r1108 : Refuted 25 s1108 :=
  refuted_of_run p1108 (cons r1107 nil)
theorem r1109 : Refuted 25 s1109 :=
  refuted_of_run p1109 nil
theorem r1110 : Refuted 25 s1110 :=
  refuted_of_run p1110 nil
theorem r1111 : Refuted 25 s1111 :=
  refuted_of_run p1111 (cons r1109 (cons r1110 nil))
theorem r1112 : Refuted 25 s1112 :=
  refuted_of_run p1112 nil
theorem r1113 : Refuted 25 s1113 :=
  refuted_of_run p1113 (cons r1112 nil)
theorem r1114 : Refuted 25 s1114 :=
  refuted_of_run p1114 nil
theorem r1115 : Refuted 25 s1115 :=
  refuted_of_run p1115 (cons r1114 nil)
theorem r1116 : Refuted 25 s1116 :=
  refuted_of_run p1116 (cons r1115 nil)
theorem r1117 : Refuted 25 s1117 :=
  refuted_of_run p1117 nil
theorem r1118 : Refuted 25 s1118 :=
  refuted_of_run p1118 (cons r1111 (cons r1113 (cons r1116 (cons r1117 nil))))
theorem r1119 : Refuted 25 s1119 :=
  refuted_of_run p1119 (cons r1118 nil)
theorem r1120 : Refuted 25 s1120 :=
  refuted_of_run p1120 (cons r1105 (cons r1106 (cons r1108 (cons r1119 nil))))
theorem r1121 : Refuted 25 s1121 :=
  refuted_of_run p1121 nil
theorem r1122 : Refuted 25 s1122 :=
  refuted_of_run p1122 nil
theorem r1123 : Refuted 25 s1123 :=
  refuted_of_run p1123 nil
theorem r1124 : Refuted 25 s1124 :=
  refuted_of_run p1124 nil
theorem r1125 : Refuted 25 s1125 :=
  refuted_of_run p1125 nil
theorem r1126 : Refuted 25 s1126 :=
  refuted_of_run p1126 nil
theorem r1127 : Refuted 25 s1127 :=
  refuted_of_run p1127 nil
theorem r1128 : Refuted 25 s1128 :=
  refuted_of_run p1128 nil
theorem r1129 : Refuted 25 s1129 :=
  refuted_of_run p1129 nil
theorem r1130 : Refuted 25 s1130 :=
  refuted_of_run p1130 nil
theorem r1131 : Refuted 25 s1131 :=
  refuted_of_run p1131 nil
theorem r1132 : Refuted 25 s1132 :=
  refuted_of_run p1132 nil
theorem r1133 : Refuted 25 s1133 :=
  refuted_of_run p1133 nil
theorem r1134 : Refuted 25 s1134 :=
  refuted_of_run p1134 nil
theorem r1135 : Refuted 25 s1135 :=
  refuted_of_run p1135 nil
theorem r1136 : Refuted 25 s1136 :=
  refuted_of_run p1136 nil
theorem r1137 : Refuted 25 s1137 :=
  refuted_of_run p1137 nil
theorem r1138 : Refuted 25 s1138 :=
  refuted_of_run p1138 nil
theorem r1139 : Refuted 25 s1139 :=
  refuted_of_run p1139 nil
theorem r1140 : Refuted 25 s1140 :=
  refuted_of_run p1140 nil
theorem r1141 : Refuted 25 s1141 :=
  refuted_of_run p1141 nil
theorem r1142 : Refuted 25 s1142 :=
  refuted_of_run p1142 nil
theorem r1143 : Refuted 25 s1143 :=
  refuted_of_run p1143 nil
theorem r1144 : Refuted 25 s1144 :=
  refuted_of_run p1144 nil
theorem r1145 : Refuted 25 s1145 :=
  refuted_of_run p1145 nil
theorem r1146 : Refuted 25 s1146 :=
  refuted_of_run p1146 nil
theorem r1147 : Refuted 25 s1147 :=
  refuted_of_run p1147 nil
theorem r1148 : Refuted 25 s1148 :=
  refuted_of_run p1148 nil
theorem r1149 : Refuted 25 s1149 :=
  refuted_of_run p1149 nil
theorem r1150 : Refuted 25 s1150 :=
  refuted_of_run p1150 nil
theorem r1151 : Refuted 25 s1151 :=
  refuted_of_run p1151 (cons r1138 (cons r1139 (cons r1140 (cons r1141 (cons r1142 (cons r1143
  (cons r1144 (cons r1145 (cons r1146 (cons r1147 (cons r1148 (cons r1149 (cons r1150
  nil)))))))))))))
theorem r1152 : Refuted 25 s1152 :=
  refuted_of_run p1152 (cons r1103 (cons r1104 (cons r1120 (cons r1121 (cons r1122 (cons r1123
  (cons r1124 (cons r1125 (cons r1126 (cons r1127 (cons r1128 (cons r1129 (cons r1130 (cons r1131
  (cons r1132 (cons r1133 (cons r1134 (cons r1135 (cons r1136 (cons r1137 (cons r1151
  nil)))))))))))))))))))))
theorem r1153 : Refuted 25 s1153 :=
  refuted_of_run p1153 (cons r1152 nil)
theorem r1154 : Refuted 25 s1154 :=
  refuted_of_run p1154 (cons r1046 (cons r1083 (cons r1086 (cons r1095 (cons r1153 nil)))))
theorem r1155 : Refuted 25 s1155 :=
  refuted_of_run p1155 (cons r1154 nil)
theorem r1156 : Refuted 25 s1156 :=
  refuted_of_run p1156 nil
theorem r1157 : Refuted 25 s1157 :=
  refuted_of_run p1157 nil
theorem r1158 : Refuted 25 s1158 :=
  refuted_of_run p1158 nil
theorem r1159 : Refuted 25 s1159 :=
  refuted_of_run p1159 (cons r1158 nil)
theorem r1160 : Refuted 25 s1160 :=
  refuted_of_run p1160 nil
theorem r1161 : Refuted 25 s1161 :=
  refuted_of_run p1161 nil
theorem r1162 : Refuted 25 s1162 :=
  refuted_of_run p1162 nil
theorem r1163 : Refuted 25 s1163 :=
  refuted_of_run p1163 nil
theorem r1164 : Refuted 25 s1164 :=
  refuted_of_run p1164 nil
theorem r1165 : Refuted 25 s1165 :=
  refuted_of_run p1165 (cons r1163 (cons r1164 nil))
theorem r1166 : Refuted 25 s1166 :=
  refuted_of_run p1166 (cons r1160 (cons r1161 (cons r1162 (cons r1165 nil))))
theorem r1167 : Refuted 25 s1167 :=
  refuted_of_run p1167 nil
theorem r1168 : Refuted 25 s1168 :=
  refuted_of_run p1168 nil
theorem r1169 : Refuted 25 s1169 :=
  refuted_of_run p1169 (cons r1167 (cons r1168 nil))
theorem r1170 : Refuted 25 s1170 :=
  refuted_of_run p1170 nil
theorem r1171 : Refuted 25 s1171 :=
  refuted_of_run p1171 nil
theorem r1172 : Refuted 25 s1172 :=
  refuted_of_run p1172 (cons r1171 nil)
theorem r1173 : Refuted 25 s1173 :=
  refuted_of_run p1173 nil
theorem r1174 : Refuted 25 s1174 :=
  refuted_of_run p1174 nil
theorem r1175 : Refuted 25 s1175 :=
  refuted_of_run p1175 (cons r1170 (cons r1172 (cons r1173 (cons r1174 nil))))
theorem r1176 : Refuted 25 s1176 :=
  refuted_of_run p1176 nil
theorem r1177 : Refuted 25 s1177 :=
  refuted_of_run p1177 nil
theorem r1178 : Refuted 25 s1178 :=
  refuted_of_run p1178 nil
theorem r1179 : Refuted 25 s1179 :=
  refuted_of_run p1179 nil
theorem r1180 : Refuted 25 s1180 :=
  refuted_of_run p1180 nil
theorem r1181 : Refuted 25 s1181 :=
  refuted_of_run p1181 nil
theorem r1182 : Refuted 25 s1182 :=
  refuted_of_run p1182 (cons r1180 (cons r1181 nil))
theorem r1183 : Refuted 25 s1183 :=
  refuted_of_run p1183 (cons r1182 nil)
theorem r1184 : Refuted 25 s1184 :=
  refuted_of_run p1184 (cons r1179 (cons r1183 nil))
theorem r1185 : Refuted 25 s1185 :=
  refuted_of_run p1185 nil
theorem r1186 : Refuted 25 s1186 :=
  refuted_of_run p1186 nil
theorem r1187 : Refuted 25 s1187 :=
  refuted_of_run p1187 nil
theorem r1188 : Refuted 25 s1188 :=
  refuted_of_run p1188 (cons r1185 (cons r1186 (cons r1187 nil)))
theorem r1189 : Refuted 25 s1189 :=
  refuted_of_run p1189 (cons r1176 (cons r1177 (cons r1178 (cons r1184 (cons r1188 nil)))))
theorem r1190 : Refuted 25 s1190 :=
  refuted_of_run p1190 nil
theorem r1191 : Refuted 25 s1191 :=
  refuted_of_run p1191 nil
theorem r1192 : Refuted 25 s1192 :=
  refuted_of_run p1192 (cons r1190 (cons r1191 nil))
theorem r1193 : Refuted 25 s1193 :=
  refuted_of_run p1193 nil
theorem r1194 : Refuted 25 s1194 :=
  refuted_of_run p1194 nil
theorem r1195 : Refuted 25 s1195 :=
  refuted_of_run p1195 (cons r1194 nil)
theorem r1196 : Refuted 25 s1196 :=
  refuted_of_run p1196 nil
theorem r1197 : Refuted 25 s1197 :=
  refuted_of_run p1197 (cons r1193 (cons r1195 (cons r1196 nil)))
theorem r1198 : Refuted 25 s1198 :=
  refuted_of_run p1198 nil
theorem r1199 : Refuted 25 s1199 :=
  refuted_of_run p1199 nil
theorem r1200 : Refuted 25 s1200 :=
  refuted_of_run p1200 nil
theorem r1201 : Refuted 25 s1201 :=
  refuted_of_run p1201 nil
theorem r1202 : Refuted 25 s1202 :=
  refuted_of_run p1202 (cons r1201 nil)
theorem r1203 : Refuted 25 s1203 :=
  refuted_of_run p1203 (cons r1198 (cons r1199 (cons r1200 (cons r1202 nil))))
theorem r1204 : Refuted 25 s1204 :=
  refuted_of_run p1204 (cons r1203 nil)
theorem r1205 : Refuted 25 s1205 :=
  refuted_of_run p1205 (cons r1159 (cons r1166 (cons r1169 (cons r1175 (cons r1189 (cons r1192
  (cons r1197 (cons r1204 nil))))))))
theorem r1206 : Refuted 25 s1206 :=
  refuted_of_run p1206 nil
theorem r1207 : Refuted 25 s1207 :=
  refuted_of_run p1207 nil
theorem r1208 : Refuted 25 s1208 :=
  refuted_of_run p1208 (cons r1206 (cons r1207 nil))
theorem r1209 : Refuted 25 s1209 :=
  refuted_of_run p1209 nil
theorem r1210 : Refuted 25 s1210 :=
  refuted_of_run p1210 nil
theorem r1211 : Refuted 25 s1211 :=
  refuted_of_run p1211 nil
theorem r1212 : Refuted 25 s1212 :=
  refuted_of_run p1212 (cons r1211 nil)
theorem r1213 : Refuted 25 s1213 :=
  refuted_of_run p1213 nil
theorem r1214 : Refuted 25 s1214 :=
  refuted_of_run p1214 (cons r1213 nil)
theorem r1215 : Refuted 25 s1215 :=
  refuted_of_run p1215 nil
theorem r1216 : Refuted 25 s1216 :=
  refuted_of_run p1216 (cons r1209 (cons r1210 (cons r1212 (cons r1214 (cons r1215 nil)))))
theorem r1217 : Refuted 25 s1217 :=
  refuted_of_run p1217 nil
theorem r1218 : Refuted 25 s1218 :=
  refuted_of_run p1218 (cons r1156 (cons r1157 (cons r1205 (cons r1208 (cons r1216 (cons r1217
  nil))))))
theorem r1219 : Refuted 25 s1219 :=
  refuted_of_run p1219 (cons r1218 nil)
theorem r1220 : Refuted 25 s1220 :=
  refuted_of_run p1220 (cons r1004 (cons r1005 (cons r1026 (cons r1155 (cons r1219 nil)))))
theorem r1221 : Refuted 25 s1221 :=
  refuted_of_run p1221 (cons r1220 nil)
theorem r1222 : Refuted 25 s1222 :=
  refuted_of_run p1222 (cons r990 (cons r991 (cons r1221 nil)))
theorem r1223 : Refuted 25 s1223 :=
  refuted_of_run p1223 nil
theorem r1224 : Refuted 25 s1224 :=
  refuted_of_run p1224 nil
theorem r1225 : Refuted 25 s1225 :=
  refuted_of_run p1225 nil
theorem r1226 : Refuted 25 s1226 :=
  refuted_of_run p1226 nil
theorem r1227 : Refuted 25 s1227 :=
  refuted_of_run p1227 nil
theorem r1228 : Refuted 25 s1228 :=
  refuted_of_run p1228 (cons r1227 nil)
theorem r1229 : Refuted 25 s1229 :=
  refuted_of_run p1229 nil
theorem r1230 : Refuted 25 s1230 :=
  refuted_of_run p1230 nil
theorem r1231 : Refuted 25 s1231 :=
  refuted_of_run p1231 (cons r1228 (cons r1229 (cons r1230 nil)))
theorem r1232 : Refuted 25 s1232 :=
  refuted_of_run p1232 nil
theorem r1233 : Refuted 25 s1233 :=
  refuted_of_run p1233 nil
theorem r1234 : Refuted 25 s1234 :=
  refuted_of_run p1234 nil
theorem r1235 : Refuted 25 s1235 :=
  refuted_of_run p1235 nil
theorem r1236 : Refuted 25 s1236 :=
  refuted_of_run p1236 nil
theorem r1237 : Refuted 25 s1237 :=
  refuted_of_run p1237 nil
theorem r1238 : Refuted 25 s1238 :=
  refuted_of_run p1238 nil
theorem r1239 : Refuted 25 s1239 :=
  refuted_of_run p1239 nil
theorem r1240 : Refuted 25 s1240 :=
  refuted_of_run p1240 nil
theorem r1241 : Refuted 25 s1241 :=
  refuted_of_run p1241 nil
theorem r1242 : Refuted 25 s1242 :=
  refuted_of_run p1242 (cons r815 (cons r817 (cons r819 (cons r842 (cons r843 (cons r1222 (cons
  r1223 (cons r1224 (cons r1225 (cons r1226 (cons r1231 (cons r1232 (cons r1233 (cons r1234 (cons
  r1235 (cons r1236 (cons r1237 (cons r1238 (cons r1239 (cons r1240 (cons r1241
  nil)))))))))))))))))))))
theorem r1243 : Refuted 25 s1243 :=
  refuted_of_run p1243 (cons r1242 nil)
theorem r1244 : Refuted 25 s1244 :=
  refuted_of_run p1244 nil
theorem r1245 : Refuted 25 s1245 :=
  refuted_of_run p1245 (cons r805 (cons r806 (cons r807 (cons r811 (cons r1243 (cons r1244
  nil))))))
theorem r1246 : Refuted 25 s1246 :=
  refuted_of_run p1246 (cons r44 (cons r82 (cons r83 (cons r84 (cons r88 (cons r100 (cons r101
  (cons r102 (cons r103 (cons r104 (cons r105 (cons r106 (cons r108 (cons r109 (cons r110 (cons
  r235 (cons r236 (cons r237 (cons r238 (cons r388 (cons r389 (cons r390 (cons r743 (cons r795
  (cons r796 (cons r797 (cons r798 (cons r800 (cons r802 (cons r803 (cons r1245
  nil)))))))))))))))))))))))))))))))
theorem r1247 : Refuted 25 s1247 :=
  refuted_of_run p1247 nil
theorem r1248 : Refuted 25 s1248 :=
  refuted_of_run p1248 nil
theorem r1249 : Refuted 25 s1249 :=
  refuted_of_run p1249 (cons r1248 nil)
theorem r1250 : Refuted 25 s1250 :=
  refuted_of_run p1250 nil
theorem r1251 : Refuted 25 s1251 :=
  refuted_of_run p1251 (cons r1250 nil)
theorem r1252 : Refuted 25 s1252 :=
  refuted_of_run p1252 nil
theorem r1253 : Refuted 25 s1253 :=
  refuted_of_run p1253 (cons r1252 nil)
theorem r1254 : Refuted 25 s1254 :=
  refuted_of_run p1254 nil
theorem r1255 : Refuted 25 s1255 :=
  refuted_of_run p1255 nil
theorem r1256 : Refuted 25 s1256 :=
  refuted_of_run p1256 nil
theorem r1257 : Refuted 25 s1257 :=
  refuted_of_run p1257 nil
theorem r1258 : Refuted 25 s1258 :=
  refuted_of_run p1258 nil
theorem r1259 : Refuted 25 s1259 :=
  refuted_of_run p1259 (cons r1256 (cons r1257 (cons r1258 nil)))
theorem r1260 : Refuted 25 s1260 :=
  refuted_of_run p1260 nil
theorem r1261 : Refuted 25 s1261 :=
  refuted_of_run p1261 nil
theorem r1262 : Refuted 25 s1262 :=
  refuted_of_run p1262 nil
theorem r1263 : Refuted 25 s1263 :=
  refuted_of_run p1263 (cons r1259 (cons r1260 (cons r1261 (cons r1262 nil))))
theorem r1264 : Refuted 25 s1264 :=
  refuted_of_run p1264 (cons r1263 nil)
theorem r1265 : Refuted 25 s1265 :=
  refuted_of_run p1265 nil
theorem r1266 : Refuted 25 s1266 :=
  refuted_of_run p1266 (cons r1253 (cons r1254 (cons r1255 (cons r1264 (cons r1265 nil)))))
theorem r1267 : Refuted 25 s1267 :=
  refuted_of_run p1267 nil
theorem r1268 : Refuted 25 s1268 :=
  refuted_of_run p1268 nil
theorem r1269 : Refuted 25 s1269 :=
  refuted_of_run p1269 (cons r1266 (cons r1267 (cons r1268 nil)))
theorem r1270 : Refuted 25 s1270 :=
  refuted_of_run p1270 nil
theorem r1271 : Refuted 25 s1271 :=
  refuted_of_run p1271 nil
theorem r1272 : Refuted 25 s1272 :=
  refuted_of_run p1272 (cons r15 (cons r1246 (cons r1247 (cons r1249 (cons r1251 (cons r1269 (cons
  r1270 (cons r1271 nil))))))))
theorem r1273 : Refuted 25 s1273 :=
  refuted_of_run p1273 nil
theorem r1274 : Refuted 25 s1274 :=
  refuted_of_run p1274 nil
theorem r1275 : Refuted 25 s1275 :=
  refuted_of_run p1275 (cons r0 (cons r1272 (cons r1273 (cons r1274 nil))))
theorem r1276 : Refuted 25 s1276 :=
  refuted_of_run p1276 nil

end ConnectedSquares.Data

namespace ConnectedSquares

theorem refuted_start_512 : Refuted 25 (start 512) := Data.r1275

theorem refuted_start_513 : Refuted 25 (start 513) := Data.r1276

end ConnectedSquares
