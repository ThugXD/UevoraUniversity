:- discontiguous inicial/2.
:- discontiguous final/2.
:- discontiguous parede/2.

% =============================================
% 1. ESTADOS INICIAIS E FINAIS
% =============================================

inicial(1, estado(pos(2,1), pos(2,2), [])).
final(1,   estado(_, pos(2,7), [])).

inicial(2, estado(pos(2,1), pos(2,2), [pos(2,4)])).
final(2,   estado(_, pos(2,7), [])).

inicial(3, estado(pos(2,1), pos(2,2), [pos(5,5)])).
final(3,   estado(_, pos(2,7), [])).

inicial(4, estado(pos(2,1), pos(2,2), [pos(2,4), pos(6,2)])).
final(4,   estado(_, pos(4,7), [])).

% =============================================
% TABULEIRO E PAREDES
% =============================================

limite(1, 7).

parede(1, pos(4,7)). parede(1, pos(1,6)). parede(1, pos(3,6)).
parede(1, pos(7,6)). parede(1, pos(4,4)). parede(1, pos(4,3)).
parede(1, pos(4,2)).

parede(2, pos(4,7)). parede(2, pos(1,6)). parede(2, pos(3,6)).
parede(2, pos(7,6)). parede(2, pos(4,4)). parede(2, pos(4,3)).
parede(2, pos(4,2)).

parede(3, pos(3,7)). parede(3, pos(1,6)). parede(3, pos(3,6)).
parede(3, pos(7,6)). parede(3, pos(4,4)). parede(3, pos(4,3)).
parede(3, pos(4,2)).

parede(4, pos(3,7)). parede(4, pos(1,6)). parede(4, pos(3,6)).
parede(4, pos(7,6)). parede(4, pos(4,4)). parede(4, pos(4,3)).
parede(4, pos(4,2)).

valida(Exemplo, pos(X,Y)) :-
    limite(Min, Max),
    X >= Min, X =< Max,
    Y >= Min, Y =< Max,
    \+ parede(Exemplo, pos(X,Y)).

% =============================================
% 2. OPERADORES DE TRANSIÇÃO
% =============================================

direccao( 0,  1).
direccao( 0, -1).
direccao(-1,  0).
direccao( 1,  0).

% Mover o Agente
transicao(Exemplo,
          estado(pos(AX,AY), Maq, Objs),
          estado(pos(NX,NY), Maq, Objs)) :-
    direccao(DX, DY),
    NX is AX + DX,
    NY is AY + DY,
    valida(Exemplo, pos(NX,NY)),
    \+ Maq = pos(NX,NY).

% Empurrar a máquina (apanha objeto automaticamente)
transicao(Exemplo,
          estado(pos(AX,AY), pos(MX,MY), Objs),
          estado(pos(MX,MY), pos(NMX,NMY), NovosObjs)) :-
    direccao(DX, DY),
    MX is AX + DX,
    MY is AY + DY,
    NMX is MX + DX,
    NMY is MY + DY,
    valida(Exemplo, pos(NMX,NMY)),
    ( member(pos(NMX,NMY), Objs) ->
        delete(Objs, pos(NMX,NMY), NovosObjs)
    ;
        NovosObjs = Objs
    ).

% =============================================
% 5. HEURÍSTICAS ADMISSÍVEIS
% =============================================

% Distância de Manhattan entre dois pontos
manhattan(pos(X1,Y1), pos(X2,Y2), D) :-
    D is abs(X1-X2) + abs(Y1-Y2).

% Saída de cada exemplo
saida(1, pos(2,7)).
saida(2, pos(2,7)).
saida(3, pos(2,7)).
saida(4, pos(4,7)).

% Heurística 1: distância de Manhattan da máquina à saída
% Admissível porque ignora paredes e objetos - nunca sobrestima
heuristica1(Exemplo, estado(_, Maq, _), H) :-
    saida(Exemplo, Saida),
    manhattan(Maq, Saida, H).

% Heurística 2: se há objetos, considera o custo de os apanhar
% h2 = dist(máquina -> objeto mais próximo) + dist(objeto -> saída)
% Admissível porque é um limite inferior do custo real
heuristica2(Exemplo, estado(_, Maq, []), H) :-
    saida(Exemplo, Saida),
    manhattan(Maq, Saida, H).

heuristica2(Exemplo, estado(_, Maq, Objs), H) :-
    Objs \= [],
    saida(Exemplo, Saida),
    % distância da máquina ao objeto mais próximo
    findall(D, (member(Obj, Objs), manhattan(Maq, Obj, D)), Ds),
    min_list(Ds, DObj),
    % distância do objeto mais próximo à saída
    findall(D2, (member(Obj2, Objs), manhattan(Obj2, Saida, D2)), Ds2),
    min_list(Ds2, DSaida),
    H is DObj + DSaida.

% =============================================
% 6. ALGORITMO A*
% =============================================

% Ponto de entrada
% Heuristica = 1 ou 2
astar(Exemplo, Heuristica, Solucao, NVisitados, NMemoria) :-
    inicial(Exemplo, Ini),
    ( Heuristica =:= 1 ->
        heuristica1(Exemplo, Ini, H)
    ;
        heuristica2(Exemplo, Ini, H)
    ),
    astar_aux(Exemplo, Heuristica, [[H,0,Ini]], [], 0,
              Solucao, NVisitados, NMemoria).

% Estado final encontrado
astar_aux(Exemplo, _, [[_,_,Estado|Resto]|Fila], Visitados, Vis,
          Solucao, TotalVis, Mem) :-
    final(Exemplo, Estado), !,
    reverse([Estado|Resto], Solucao),
    TotalVis is Vis + 1,
    length(Fila, TF),
    Mem is TF + 1.

% Estado já visitado - ignorar
astar_aux(Exemplo, Heuristica, [[_,_,Estado|_]|Fila], Visitados, Vis,
          Solucao, TotalVis, Mem) :-
    member(Estado, Visitados), !,
    astar_aux(Exemplo, Heuristica, Fila, Visitados, Vis,
              Solucao, TotalVis, Mem).

% Expandir estado
astar_aux(Exemplo, Heuristica, [[_,G,Estado|Resto]|Fila], Visitados, Vis,
          Solucao, TotalVis, Mem) :-
    G1 is G + 1,
    findall([F,G1,Novo,Estado|Resto],
            (transicao(Exemplo, Estado, Novo),
             \+ member(Novo, Visitados),
             \+ member(Novo, [Estado|Resto]),
             ( Heuristica =:= 1 ->
                 heuristica1(Exemplo, Novo, H)
             ;
                 heuristica2(Exemplo, Novo, H)
             ),
             F is G1 + H),
            Filhos),
    append(Fila, Filhos, FilaTemp),
    % ordenar por F (primeiro elemento)
    msort(FilaTemp, NovaFila),
    Vis1 is Vis + 1,
    astar_aux(Exemplo, Heuristica, NovaFila, [Estado|Visitados], Vis1,
              Solucao, TotalVis, Mem).

% =============================================
% QUERIES PARA TESTAR
% =============================================
% ?- astar(1, 1, Solucao, Visitados, Memoria).
% ?- astar(1, 2, Solucao, Visitados, Memoria).
% ?- astar(2, 1, Solucao, Visitados, Memoria).
% ?- astar(2, 2, Solucao, Visitados, Memoria).
% ?- astar(3, 1, Solucao, Visitados, Memoria).
% ?- astar(3, 2, Solucao, Visitados, Memoria).
% ?- astar(4, 1, Solucao, Visitados, Memoria).
% ?- astar(4, 2, Solucao, Visitados, Memoria).