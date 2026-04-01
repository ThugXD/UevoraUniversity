% ============================================================
%  QUADRADO LATINO - 2º Trabalho de Inteligencia Artificial
%  Universidade de Evora - 2025/2026
% ============================================================
%
% REPRESENTACAO DO PROBLEMA (Seccao A)
%
% ESTADO:
%   Lista plana de N*N inteiros, lida linha a linha.
%   Exemplo n=3: [X11,X12,X13, X21,X22,X23, X31,X32,X33]
%   Xij = valor na linha i, coluna j.
%
% VARIAVEIS:
%   Nome:    Xij  (posicao na lista: (i-1)*N + j, 0-indexed)
%   Dominio: {1, 2, ..., N}
%   Valor:   inteiro em {1..N} quando atribuido
%
% ESTADO INICIAL:
%   Lista de N*N variaveis livres (nao instanciadas).
%   Os dominios sao geridos explicitamente em FC e MRV.
%
% RESTRICÕES (predicado ve_restricoes/2):
%   R1: Em cada linha, todos os valores sao diferentes.
%   R2: Em cada coluna, todos os valores sao diferentes.
%
% OPERADOR SUCESSOR:
%   Dado o estado parcial (primeiros K valores atribuidos),
%   atribui um valor do dominio a celula K+1, produzindo
%   um novo estado parcial — se nao violar R1 nem R2.
%
% ============================================================

:- dynamic nos_bt/1, nos_fc/1, nos_mrv/1.

% --- Utilitarios ---

dominio(N, Dom) :- numlist(1, N, Dom).

todos_dif([]).
todos_dif([H|T]) :-
    integer(H),
    \+ member(H, T),
    todos_dif(T).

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

% ============================================================
%  PREDICADO ve_restricoes/2
% ============================================================
ve_restricoes(Board, N) :-
    Last is N - 1,
    forall(between(0,Last,R), (linha(Board,N,R,L),    todos_dif(L))),
    forall(between(0,Last,C), (coluna(Board,N,C,Col), todos_dif(Col))).

% ============================================================
%  SECCAO B — BACKTRACKING SIMPLES
% ============================================================

resolve_bt(N, Board, Nos) :-
    retractall(nos_bt(_)), assert(nos_bt(0)),
    Total is N * N,
    length(Board, Total),
    dominio(N, Dom),
    bt(Board, Board, N, Dom, 0),
    nos_bt(Nos).

bt([], _, _, _, _) :- !.
bt([H|T], Board, N, Dom, Idx) :-
    retract(nos_bt(K)), K1 is K+1, assert(nos_bt(K1)),
    member(H, Dom),
    Row is Idx // N,
    Col is Idx mod N,
    Start is Row * N,
    Prev is Idx - 1,
    % sem conflito na linha (celulas anteriores da mesma linha)
    \+ (between(Start, Prev, P), nth0(P, Board, V), integer(V), V =:= H),
    % sem conflito na coluna (celulas anteriores da mesma coluna)
    \+ (between(0, Prev, P), P mod N =:= Col, nth0(P, Board, V), integer(V), V =:= H),
    Idx1 is Idx + 1,
    bt(T, Board, N, Dom, Idx1).

resolve_bt_todas(N, Sols, Nos) :-
    retractall(nos_bt(_)), assert(nos_bt(0)),
    Total is N * N,
    dominio(N, Dom),
    findall(B, (length(B,Total), bt(B,B,N,Dom,0)), Sols),
    nos_bt(Nos).

% ============================================================
%  SECCAO C — FORWARD CHECKING
% ============================================================

resolve_fc(N, Board, Nos) :-
    retractall(nos_fc(_)), assert(nos_fc(0)),
    Total is N * N,
    length(Board, Total),
    dominio(N, Dom),
    length(Doms, Total),
    maplist(=(Dom), Doms),
    fc(Board, Board, Doms, N, 0),
    nos_fc(Nos).

fc([], _, _, _, _) :- !.
fc([H|T], Board, Doms, N, Idx) :-
    retract(nos_fc(K)), K1 is K+1, assert(nos_fc(K1)),
    nth0(Idx, Doms, DomIdx),
    member(H, DomIdx),
    Row is Idx // N,
    Col is Idx mod N,
    Idx1 is Idx + 1,
    propaga(Doms, N, Row, Col, H, Idx, NovoDoms),
    length(Doms, Total),
    Last is Total - 1,
    \+ (between(Idx1, Last, I), nth0(I, NovoDoms, D), D = []),
    fc(T, Board, NovoDoms, N, Idx1).

propaga(Doms, N, Row, Col, Val, Idx, NovoDoms) :-
    length(Doms, Total),
    Last is Total - 1,
    numlist(0, Last, Idxs),
    maplist(propaga_cell(N, Row, Col, Val, Idx), Idxs, Doms, NovoDoms).

propaga_cell(N, Row, Col, Val, CurIdx, I, Dom, NovoDom) :-
    ( I > CurIdx, (I // N =:= Row ; I mod N =:= Col) ->
        subtract(Dom, [Val], NovoDom)
    ;
        NovoDom = Dom
    ).

resolve_fc_todas(N, Sols, Nos) :-
    retractall(nos_fc(_)), assert(nos_fc(0)),
    Total is N * N,
    dominio(N, Dom),
    length(Doms0, Total),
    maplist(=(Dom), Doms0),
    findall(B, (length(B,Total), fc(B,B,Doms0,N,0)), Sols),
    nos_fc(Nos).

% ============================================================
%  SECCAO D — FC + MRV (Minimum Remaining Values)
% ============================================================

resolve_mrv(N, Board, Nos) :-
    retractall(nos_mrv(_)), assert(nos_mrv(0)),
    Total is N * N,
    length(Board, Total),
    dominio(N, Dom),
    Last is Total - 1,
    numlist(0, Last, Idxs),
    maplist(par(Dom), Idxs, Variaveis),
    mrv(Board, Variaveis, N),
    nos_mrv(Nos).

par(Dom, Idx, Idx-Dom).

mrv(_, [], _) :- !.
mrv(Board, Vars, N) :-
    retract(nos_mrv(K)), K1 is K+1, assert(nos_mrv(K1)),
    mrv_select(Vars, Idx-Dom, Resto),
    member(Val, Dom),
    nth0(Idx, Board, Val),
    Row is Idx // N,
    Col is Idx mod N,
    maplist(remove_se_afeta(N, Row, Col, Val), Resto, NovoResto),
    \+ member(_-[], NovoResto),
    mrv(Board, NovoResto, N).

mrv_select([H|T], Best, Rest) :-
    mrv_select_aux(T, H, Best, [], Rest).

mrv_select_aux([], Cur, Cur, Acc, Acc).
mrv_select_aux([H|T], Cur, Best, Acc, Rest) :-
    Cur = _-DC, H = _-DH,
    length(DC, LC), length(DH, LH),
    ( LH < LC ->
        mrv_select_aux(T, H, Best, [Cur|Acc], Rest)
    ;
        mrv_select_aux(T, Cur, Best, [H|Acc], Rest)
    ).

remove_se_afeta(N, Row, Col, Val, I-Dom, I-NovoDom) :-
    ( (I // N =:= Row ; I mod N =:= Col) ->
        subtract(Dom, [Val], NovoDom)
    ;
        NovoDom = Dom
    ).

resolve_mrv_todas(N, Sols, Nos) :-
    retractall(nos_mrv(_)), assert(nos_mrv(0)),
    Total is N * N,
    dominio(N, Dom),
    Last is Total - 1,
    numlist(0, Last, Idxs),
    maplist(par(Dom), Idxs, Vars0),
    findall(B, (length(B,Total), mrv(B,Vars0,N)), Sols),
    nos_mrv(Nos).

% ============================================================
%  SECCAO E — TESTAR PARA N = 3..9
% ============================================================

testa_n(N) :-
    format("~n========================================~n"),
    format("  QUADRADO LATINO N = ~w~n", [N]),
    format("========================================~n"),

    format("~n[Backtracking]~n"),
    ( resolve_bt(N, B1, N1) ->
        format("  Primeira solucao: ~w nos~n", [N1]),
        imprime(B1, N)
    ;   format("  Sem solucao~n") ),
    resolve_bt_todas(N, S1, NT1),
    length(S1, C1),
    format("  Todas (~w solucoes): ~w nos~n", [C1, NT1]),

    format("~n[Forward Checking]~n"),
    ( resolve_fc(N, B2, N2) ->
        format("  Primeira solucao: ~w nos~n", [N2]),
        imprime(B2, N)
    ;   format("  Sem solucao~n") ),
    resolve_fc_todas(N, S2, NT2),
    length(S2, C2),
    format("  Todas (~w solucoes): ~w nos~n", [C2, NT2]),

    format("~n[FC + MRV]~n"),
    ( resolve_mrv(N, B3, N3) ->
        format("  Primeira solucao: ~w nos~n", [N3]),
        imprime(B3, N)
    ;   format("  Sem solucao~n") ),
    resolve_mrv_todas(N, S3, NT3),
    length(S3, C3),
    format("  Todas (~w solucoes): ~w nos~n", [C3, NT3]).

testa_todos :-
    forall(member(N, [3,4,5,6,7,8,9]), testa_n(N)).

% ============================================================
%  CONSULTAS RAPIDAS:
%
%  ?- resolve_bt(3, Board, Nos), imprime(Board, 3).
%  ?- resolve_bt_todas(3, Sols, Nos), length(Sols, C).
%  ?- resolve_fc(3, Board, Nos), imprime(Board, 3).
%  ?- resolve_fc_todas(3, Sols, Nos), length(Sols, C).
%  ?- resolve_mrv(3, Board, Nos), imprime(Board, 3).
%  ?- resolve_mrv_todas(3, Sols, Nos), length(Sols, C).
%  ?- testa_n(3).
%  ?- testa_todos.
% ============================================================