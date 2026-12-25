add_library(goto2gil goto2gil.cpp annotations.cpp check.cpp expressions.cpp facts.cpp gil.cpp
                     globals.cpp instructions.cpp locals.cpp names.cpp
                     print.cpp refusal.cpp runtime.cpp types.cpp)

target_include_directories(goto2gil
    PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}
    PRIVATE ${CMAKE_CURRENT_BINARY_DIR}
)

target_link_libraries(goto2gil PUBLIC esbmc_common gotoprograms
                      PRIVATE nlohmann_json::nlohmann_json)
