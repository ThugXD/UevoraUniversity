:- dynamic nos_bt/1, nos_fc/1, nos_mrv/1.

dominio(N, Dom) :- numlist(1, N, Dom).

todos_dif([]).
todos_dif([H|T]) :- integer(H), \+ member(H, T), todos_dif(T).

linha(Board, N, Row, Linha) :-
    Start is Row * N,
    length(Pre, Start),
    append(Pre, Rest, Board),
    length(Linha, N),
    append(Linha, _, Rest).

coluna(Board, N, Col, Coluna) :-
    length(Board, Total),
    NumRows is Total // N,
    Last is NumRows - 1,
    findall(V, (between(0,Last,R), Idx is R*N+Col, nth0(Idx,Board,V)), Coluna).

imprime(Board, N) :-
    Last is N - 1,
    forall(between(0,Last,R), (linha(Board,N,R,L), writeln(L))).

% restricoes de desigualdade: lt(I,J) => Board[I] < Board[J]
% Tabuleiro do enunciado (n=4), indexacao 0-based linha a linha:
%   Indices: (R,C) -> R*4+C
%   lt(1,5)  : (0,1)<(1,1)
%   lt(2,6)  : (0,2)<(1,2)
%   lt(6,5)  : (1,2)<(1,1)  i.e. (1,1)>(1,2)
%   lt(7,6)  : (1,3)<(1,2)  i.e. (1,2)>(1,3)
%   lt(6,10) : (1,2)<(2,2)
%   lt(7,11) : (1,3)<(2,3)
%   lt(15,11): (3,3)<(2,3)  i.e. (2,3)>(3,3)
restricoes_futoshiki(4, [lt(1,5), lt(2,6), lt(6,5), lt(7,6), lt(6,10), lt(7,11), lt(15,11)]).

ve_desig_parcial(Board, Restr, Idx) :-
    forall(member(lt(A,B), Restr), (
        ( A =:= Idx ; B =:= Idx ) ->
            nth0(A, Board, VA), nth0(B, Board, VB),
            ( integer(VA), integer(VB) -> VA < VB ; true )
        ; true
    )).

ve_restricoes(Board, N, Restr) :-
    Last is N - 1,
    forall(between(0,Last,R), (linha(Board,N,R,L), todos_dif(L))),
    forall(between(0,Last,C), (coluna(Board,N,C,Col), todos_dif(Col))),
    forall(member(lt(I,J), Restr), (
        nth0(I,Board,VI), nth0(J,Board,VJ), integer(VI), integer(VJ), VI < VJ
    )).

% ============================================================
%  SECCAO B - BACKTRACKING
% ============================================================

resolve_bt(N, Board, Nos) :-
    restricoes_futoshiki(N, Restr),
    retractall(nos_bt(_)), assert(nos_bt(0)),
    Total is N * N, length(Board, Total), dominio(N, Dom),
    bt(Board, Board, N, Dom, Restr, 0),
    nos_bt(Nos).

bt([], _, _, _, _, _) :- !.
bt([H|T], Board, N, Dom, Restr, Idx) :-
    retract(nos_bt(K)), K1 is K+1, assert(nos_bt(K1)),
    member(H, Dom),
    Row is Idx // N, Col is Idx mod N,
    Start is Row * N, Prev is Idx - 1,
    \+ (between(Start, Prev, P), nth0(P,Board,V), integer(V), V =:= H),
    \+ (between(0, Prev, P), P mod N =:= Col, nth0(P,Board,V), integer(V), V =:= H),
    ve_desig_parcial(Board, Restr, Idx),
    Idx1 is Idx + 1,
    bt(T, Board, N, Dom, Restr, Idx1).

resolve_bt_todas(N, Sols, Nos) :-
    restricoes_futoshiki(N, Restr),
    retractall(nos_bt(_)), assert(nos_bt(0)),
    Total is N * N, dominio(N, Dom),
    findall(B, (length(B,Total), bt(B,B,N,Dom,Restr,0)), Sols),
    nos_bt(Nos).

% ============================================================
%  SECCAO C - FORWARD CHECKING
% ============================================================

resolve_fc(N, Board, Nos) :-
    restricoes_futoshiki(N, Restr),
    retractall(nos_fc(_)), assert(nos_fc(0)),
    Total is N * N, length(Board, Total), dominio(N, Dom),
    length(Doms, Total), maplist(=(Dom), Doms),
    fc(Board, Board, Doms, N, Restr, 0),
    nos_fc(Nos).

fc([], _, _, _, _, _) :- !.
fc([H|T], Board, Doms, N, Restr, Idx) :-
    retract(nos_fc(K)), K1 is K+1, assert(nos_fc(K1)),
    nth0(Idx, Doms, DomIdx),
    member(H, DomIdx),
    Row is Idx // N, Col is Idx mod N,
    Idx1 is Idx + 1,
    ve_desig_parcial(Board, Restr, Idx),
    propaga(Doms, N, Row, Col, H, Idx, NovoDoms),
    length(Doms, Total), Last is Total - 1,
    \+ (between(Idx1, Last, I), nth0(I, NovoDoms, D), D = []),
    fc(T, Board, NovoDoms, N, Restr, Idx1).

propaga(Doms, N, Row, Col, Val, Idx, NovoDoms) :-
    length(Doms, Total), Last is Total - 1,
    numlist(0, Last, Idxs),
    maplist(propaga_cell(N, Row, Col, Val, Idx), Idxs, Doms, NovoDoms).

propaga_cell(N, Row, Col, Val, CurIdx, I, Dom, NovoDom) :-
    ( I > CurIdx, (I // N =:= Row ; I mod N =:= Col) ->
        subtract(Dom, [Val], NovoDom)
    ;   NovoDom = Dom ).

resolve_fc_todas(N, Sols, Nos) :-
    restricoes_futoshiki(N, Restr),
    retractall(nos_fc(_)), assert(nos_fc(0)),
    Total is N * N, dominio(N, Dom),
    length(Doms0, Total), maplist(=(Dom), Doms0),
    findall(B, (length(B,Total), fc(B,B,Doms0,N,Restr,0)), Sols),
    nos_fc(Nos).

% ============================================================
%  SECCAO D - FC + MRV + propagacao de desigualdades
% ============================================================

resolve_mrv(N, Board, Nos) :-
    restricoes_futoshiki(N, Restr),
    retractall(nos_mrv(_)), assert(nos_mrv(0)),
    Total is N * N, length(Board, Total), dominio(N, Dom),
    Last is Total - 1, numlist(0, Last, Idxs),
    maplist(par(Dom), Idxs, Vars),
    mrv(Board, Vars, N, Restr),
    nos_mrv(Nos).

par(Dom, Idx, Idx-Dom).

mrv(_, [], _, _) :- !.
mrv(Board, Vars, N, Restr) :-
    retract(nos_mrv(K)), K1 is K+1, assert(nos_mrv(K1)),
    mrv_select(Vars, Idx-Dom, Resto),
    member(Val, Dom),
    nth0(Idx, Board, Val),
    ve_desig_parcial(Board, Restr, Idx),
    Row is Idx // N, Col is Idx mod N,
    maplist(remove_se_afeta(N, Row, Col, Val), Resto, Resto1),
    % propagar desigualdades nos dominios restantes
    propaga_desig(Board, Restr, Resto1, Resto2),
    \+ member(_-[], Resto2),
    mrv(Board, Resto2, N, Restr).

% Para cada restricao lt(A,B): se A foi atribuido, filtra dom de B; vice-versa
propaga_desig(Board, Restr, Vars, NovoVars) :-
    foldl(propaga_desig_restr(Board), Restr, Vars, NovoVars).

propaga_desig_restr(Board, lt(A,B), Vars, NovoVars) :-
    ( nth0(A, Board, VA), integer(VA) ->
        % VA atribuido: dom de B deve ser > VA
        maplist(filtra_maior(B, VA), Vars, NovoVars)
    ; nth0(B, Board, VB), integer(VB) ->
        % VB atribuido: dom de A deve ser < VB
        maplist(filtra_menor(A, VB), Vars, NovoVars)
    ;   NovoVars = Vars ).

filtra_maior(Alvo, Min, I-Dom, I-NovoDom) :-
    ( I =:= Alvo -> include(maior_que(Min), Dom, NovoDom) ; NovoDom = Dom ).
filtra_menor(Alvo, Max, I-Dom, I-NovoDom) :-
    ( I =:= Alvo -> include(menor_que(Max), Dom, NovoDom) ; NovoDom = Dom ).

maior_que(Min, X) :- X > Min.
menor_que(Max, X) :- X < Max.

mrv_select([H|T], Best, Rest) :- mrv_select_aux(T, H, Best, [], Rest).

mrv_select_aux([], Cur, Cur, Acc, Acc).
mrv_select_aux([H|T], Cur, Best, Acc, Rest) :-
    Cur = _-DC, H = _-DH,
    length(DC, LC), length(DH, LH),
    ( LH < LC ->
        mrv_select_aux(T, H, Best, [Cur|Acc], Rest)
    ;   mrv_select_aux(T, Cur, Best, [H|Acc], Rest) ).

remove_se_afeta(N, Row, Col, Val, I-Dom, I-NovoDom) :-
    ( (I // N =:= Row ; I mod N =:= Col) ->
        subtract(Dom, [Val], NovoDom)
    ;   NovoDom = Dom ).

resolve_mrv_todas(N, Sols, Nos) :-
    restricoes_futoshiki(N, Restr),
    retractall(nos_mrv(_)), assert(nos_mrv(0)),
    Total is N * N, dominio(N, Dom),
    Last is Total - 1, numlist(0, Last, Idxs),
    maplist(par(Dom), Idxs, Vars0),
    findall(B, (length(B,Total), mrv(B,Vars0,N,Restr)), Sols),
    nos_mrv(Nos).

% ============================================================
%  TESTAR
% ============================================================

testa_futoshiki :-
    N = 4,
    format("~n=== FUTOSHIKI N=~w ===~n", [N]),
    format("~n[Backtracking]~n"),
    ( resolve_bt(N, B1, N1) -> format("  Primeira solucao: ~w nos~n",[N1]), imprime(B1,N)
    ; format("  Sem solucao~n") ),
    resolve_bt_todas(N, S1, NT1), length(S1,C1),
    format("  Todas (~w solucoes): ~w nos~n",[C1,NT1]),
    format("~n[Forward Checking]~n"),
    ( resolve_fc(N, B2, N2) -> format("  Primeira solucao: ~w nos~n",[N2]), imprime(B2,N)
    ; format("  Sem solucao~n") ),
    resolve_fc_todas(N, S2, NT2), length(S2,C2),
    format("  Todas (~w solucoes): ~w nos~n",[C2,NT2]),
    format("~n[FC + MRV]~n"),
    ( resolve_mrv(N, B3, N3) -> format("  Primeira solucao: ~w nos~n",[N3]), imprime(B3,N)
    ; format("  Sem solucao~n") ),
    resolve_mrv_todas(N, S3, NT3), length(S3,C3),
    format("  Todas (~w solucoes): ~w nos~n",[C3,NT3]).

% ?- testa_futoshiki.
% ?- resolve_bt(4, Board, Nos), imprime(Board, 4).
% ?- resolve_fc(4, Board, Nos), imprime(Board, 4).
% ?- resolve_mrv(4, Board, Nos), imprime(Board, 4).